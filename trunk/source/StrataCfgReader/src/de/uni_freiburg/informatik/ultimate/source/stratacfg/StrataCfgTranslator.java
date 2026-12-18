/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE StrataCfgReader plug-in.
 *
 * The ULTIMATE StrataCfgReader plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE StrataCfgReader plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE StrataCfgReader plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE StrataCfgReader plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE StrataCfgReader plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.source.stratacfg;

import java.util.EnumSet;

import de.uni_freiburg.informatik.ultimate.core.lib.translation.DefaultTranslator;
import de.uni_freiburg.informatik.ultimate.core.lib.translation.ProgramExecutionFormatter;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.translation.AtomicTraceElement;
import de.uni_freiburg.informatik.ultimate.core.model.translation.AtomicTraceElement.StepInfo;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IBacktranslationValueProvider;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IProgramExecution;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.IcfgBacktranslationValueProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * The translator of the {@code cfg-smt} reader. Traces stay on the level of the ICFG, but a program execution is
 * printed with the source range of each edge (its {@link ILocation}), which the ICFG's own printer leaves out.
 */
public class StrataCfgTranslator extends DefaultTranslator<IcfgEdge, IcfgEdge, Term, Term, String, String, Object> {

	public StrataCfgTranslator() {
		super(IcfgEdge.class, IcfgEdge.class, Term.class, Term.class);
	}

	@Override
	public IProgramExecution<IcfgEdge, Term>
			translateProgramExecution(final IProgramExecution<IcfgEdge, Term> programExecution) {
		return new LocatedProgramExecution(super.translateProgramExecution(programExecution));
	}

	/** Takes line, column and file of a step from its {@link ILocation}. */
	private static final class LocationValueProvider extends IcfgBacktranslationValueProvider<IcfgEdge> {

		private static ILocation location(final IcfgEdge step) {
			final ILocation loc = ILocation.getAnnotation(step);
			return loc == null || loc.getStartLine() < 0 ? null : loc;
		}

		@Override
		public int getStartLineNumberFromStep(final IcfgEdge step) {
			final ILocation loc = location(step);
			return loc == null ? -1 : loc.getStartLine();
		}

		@Override
		public int getEndLineNumberFromStep(final IcfgEdge step) {
			final ILocation loc = location(step);
			return loc == null ? -1 : loc.getEndLine();
		}

		@Override
		public int getLineNumberFromStep(final IcfgEdge step, final EnumSet<StepInfo> stepInfo) {
			return getStartLineNumberFromStep(step);
		}

		@Override
		public int getColumnNumberFromStep(final IcfgEdge step, final EnumSet<StepInfo> stepInfo) {
			final ILocation loc = location(step);
			return loc == null ? -1 : loc.getStartColumn();
		}

		@Override
		public String getFileNameFromStep(final IcfgEdge step) {
			final ILocation loc = ILocation.getAnnotation(step);
			return loc == null ? null : loc.getFileName();
		}

		@Override
		public String getOriginFileNameFromStep(final IcfgEdge step) {
			return getFileNameFromStep(step);
		}
	}

	/** A program execution that is printed with the locations of its steps. */
	private static final class LocatedProgramExecution implements IProgramExecution<IcfgEdge, Term> {

		private final IProgramExecution<IcfgEdge, Term> mExecution;
		private final LocationValueProvider mValueProvider = new LocationValueProvider();

		LocatedProgramExecution(final IProgramExecution<IcfgEdge, Term> execution) {
			mExecution = execution;
		}

		@Override
		public int getLength() {
			return mExecution.getLength();
		}

		@Override
		public AtomicTraceElement<IcfgEdge> getTraceElement(final int index) {
			return mExecution.getTraceElement(index);
		}

		@Override
		public ProgramState<Term> getProgramState(final int index) {
			return mExecution.getProgramState(index);
		}

		@Override
		public ProgramState<Term> getInitialProgramState() {
			return mExecution.getInitialProgramState();
		}

		@Override
		public Class<Term> getExpressionClass() {
			return mExecution.getExpressionClass();
		}

		@Override
		public Class<? extends IcfgEdge> getTraceElementClass() {
			return mExecution.getTraceElementClass();
		}

		@Override
		public boolean isConcurrent() {
			return mExecution.isConcurrent();
		}

		@Override
		public IBacktranslationValueProvider<IcfgEdge, Term> getBacktranslationValueProvider() {
			return mValueProvider;
		}

		@Override
		public String toString() {
			return new ProgramExecutionFormatter<>(mValueProvider).formatProgramExecution(this);
		}
	}
}
