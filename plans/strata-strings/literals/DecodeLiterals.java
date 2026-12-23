import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;

import de.uni_freiburg.informatik.ultimate.logic.StringLiterals;

/**
 * Reads one literal text per line (the text between the quotes, "" already read as one quote, with \n written as
 * the two characters backslash n), prints "OK TAB text TAB canonical TAB code points" per line, or "FAIL TAB text TAB message".
 */
public final class DecodeLiterals {
	public static void main(final String[] args) throws Exception {
		final BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
		String line;
		while ((line = in.readLine()) != null) {
			try {
				final int[] cps = StringLiterals.decode(line);
				final StringBuilder sb = new StringBuilder();
				for (final int cp : cps) {
					sb.append(sb.length() == 0 ? "" : ",").append(cp);
				}
				System.out.println("OK\t" + line + "\t" + StringLiterals.encode(cps) + "\t" + sb);
			} catch (final RuntimeException e) {
				System.out.println("FAIL\t" + line + "\t" + e.getMessage());
			}
		}
	}
}
