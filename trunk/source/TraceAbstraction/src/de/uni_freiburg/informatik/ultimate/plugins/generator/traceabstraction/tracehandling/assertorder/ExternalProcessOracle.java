/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceAbstraction plug-in.
 *
 * The ULTIMATE TraceAbstraction plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceAbstraction plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceAbstraction plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceAbstraction plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceAbstraction plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.assertorder;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.TimeUnit;

import com.google.gson.JsonObject;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswer;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleMode;

/**
 * Asks an external command: the request (JSON) goes to its stdin, the answer (JSON) is read from its stdout. The
 * command runs with {@code /bin/sh -c} and inherits the environment (e.g. an API key); the request key is passed in
 * the environment variable {@value #ENV_REQUEST_KEY}.
 *
 * If an answer file is given, answers recorded there are replayed without running the command, and every new usable
 * answer is appended to it (record and replay).
 */
public class ExternalProcessOracle extends AbstractJsonOracle {

	public static final String ENV_REQUEST_KEY = "ULTIMATE_ASSERT_ORDER_REQUEST_KEY";
	private static final int MAX_STDERR_IN_LOG = 2000;

	private final String mCommand;
	private final long mTimeoutMillis;
	private final RecordedAnswers mRecorded;

	public ExternalProcessOracle(final String command, final int timeoutSeconds, final RecordedAnswers recorded,
			final ILogger logger) {
		super(logger);
		if (command == null) {
			throw new IllegalArgumentException("The EXTERNAL_PROCESS assertion order oracle needs a command");
		}
		mCommand = command;
		mTimeoutMillis = TimeUnit.SECONDS.toMillis(timeoutSeconds);
		mRecorded = recorded;
	}

	@Override
	protected OracleAnswer ask(final String key, final JsonObject requestJson, final OracleMode mode) {
		if (mRecorded != null) {
			final JsonObject recorded = mRecorded.get(key);
			if (recorded != null) {
				mLogger.info("Assertion order oracle: replaying recorded answer for request " + key);
				return OracleJson.parseAnswer(recorded, mode);
			}
		}
		final String stdout;
		try {
			stdout = run(key, AssertOrderLog.toJson(requestJson));
		} catch (final IOException e) {
			return OracleAnswer.failure("oracle command failed: " + e.getMessage());
		} catch (final InterruptedException e) {
			Thread.currentThread().interrupt();
			return OracleAnswer.failure("interrupted while waiting for the oracle command");
		}
		if (stdout == null) {
			return OracleAnswer.failure("oracle command timed out after " + mTimeoutMillis + " ms");
		}
		final OracleAnswer answer = OracleJson.parseAnswer(stdout, mode);
		if (!answer.isFailure() && mRecorded != null) {
			try {
				mRecorded.record(key, requestJson, OracleJson.answerToJson(answer));
			} catch (final IOException e) {
				mLogger.warn("Could not record oracle answer: " + e.getMessage());
			}
		}
		return answer;
	}

	/**
	 * @return the command's stdout, or null on timeout
	 */
	private String run(final String key, final String input) throws IOException, InterruptedException {
		final ProcessBuilder builder = new ProcessBuilder("/bin/sh", "-c", mCommand);
		builder.environment().put(ENV_REQUEST_KEY, key);
		final Process process = builder.start();
		final CompletableFuture<byte[]> stdout = readAsync(process.getInputStream());
		final CompletableFuture<byte[]> stderr = readAsync(process.getErrorStream());
		try (OutputStream stdin = process.getOutputStream()) {
			stdin.write(input.getBytes(StandardCharsets.UTF_8));
		} catch (final IOException e) {
			// the command may exit without reading its input; its exit code tells what happened
			mLogger.warn("Could not write the request to the oracle command: " + e.getMessage());
		}
		if (!process.waitFor(mTimeoutMillis, TimeUnit.MILLISECONDS)) {
			process.destroyForcibly();
			return null;
		}
		final String out = getText(stdout);
		final String err = getText(stderr);
		if (process.exitValue() != 0) {
			throw new IOException("exit code " + process.exitValue() + ", stderr: "
					+ err.substring(Math.max(0, err.length() - MAX_STDERR_IN_LOG)));
		}
		if (!err.isBlank()) {
			mLogger.info("Oracle command stderr: " + err.substring(Math.max(0, err.length() - MAX_STDERR_IN_LOG)));
		}
		return out;
	}

	private static CompletableFuture<byte[]> readAsync(final InputStream stream) {
		return CompletableFuture.supplyAsync(() -> {
			try (stream) {
				final ByteArrayOutputStream buffer = new ByteArrayOutputStream();
				stream.transferTo(buffer);
				return buffer.toByteArray();
			} catch (final IOException e) {
				return new byte[0];
			}
		});
	}

	private static String getText(final CompletableFuture<byte[]> future) throws InterruptedException {
		try {
			return new String(future.get(), StandardCharsets.UTF_8);
		} catch (final ExecutionException e) {
			return "";
		}
	}
}
