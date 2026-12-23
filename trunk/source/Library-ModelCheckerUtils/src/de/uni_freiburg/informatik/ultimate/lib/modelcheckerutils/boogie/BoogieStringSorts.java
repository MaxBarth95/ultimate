/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtils Library.
 *
 * The ULTIMATE ModelCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.boogie;

import java.util.HashSet;
import java.util.Optional;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieVisitor;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ASTType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.PrimitiveType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.StructType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;

/**
 * How a Boogie program uses the SMT-LIB theory of strings and regular expressions. Boogie has no string type of its
 * own: a program uses them exactly through types declared with the attribute {@code {:builtin "String"}} or
 * {@code {:builtin "RegLan"}} (see {@link TypeSortTranslator}).
 */
public final class BoogieStringSorts {

	private BoogieStringSorts() {
		// static methods only
	}

	/**
	 * @return the first type declaration of the unit that is the builtin sort {@code RegLan}, if there is one. A
	 *         program uses regular expressions exactly through such a type.
	 */
	public static Optional<TypeDeclaration> findRegLanTypeDeclaration(final Unit unit) {
		for (final Declaration decl : unit.getDeclarations()) {
			if (decl instanceof TypeDeclaration && SmtSortUtils.REGLAN_SORT.equals(builtin(decl))) {
				return Optional.of((TypeDeclaration) decl);
			}
		}
		return Optional.empty();
	}

	/**
	 * Finds a symbol of sort {@code RegLan}, or of a sort that contains it: a variable, constant, parameter, quantified
	 * variable or function that is not builtin, whose type mentions the builtin type {@code RegLan} or a synonym of it.
	 * The signatures of builtin functions such as {@code re.*} do not count, since they introduce no symbol. cvc5
	 * rejects every query in which such a symbol is free ("Regular expression variables are not supported").
	 *
	 * @return the name of the type through which the first such symbol was found, if there is one
	 */
	public static Optional<String> findRegLanSymbol(final Unit unit) {
		final Set<String> regLanTypes = new HashSet<>();
		for (final Declaration decl : unit.getDeclarations()) {
			if (decl instanceof TypeDeclaration && SmtSortUtils.REGLAN_SORT.equals(builtin(decl))) {
				regLanTypes.add(((TypeDeclaration) decl).getIdentifier());
			}
		}
		if (regLanTypes.isEmpty()) {
			return Optional.empty();
		}
		// synonyms of types that mention RegLan, to a fixpoint
		boolean changed = true;
		while (changed) {
			changed = false;
			for (final Declaration decl : unit.getDeclarations()) {
				if (decl instanceof TypeDeclaration) {
					final TypeDeclaration typeDecl = (TypeDeclaration) decl;
					if (typeDecl.getSynonym() != null && !regLanTypes.contains(typeDecl.getIdentifier())
							&& mentions(typeDecl.getSynonym(), regLanTypes)) {
						regLanTypes.add(typeDecl.getIdentifier());
						changed = true;
					}
				}
			}
		}
		final RegLanTypeFinder finder = new RegLanTypeFinder(regLanTypes);
		for (final Declaration decl : unit.getDeclarations()) {
			if (decl instanceof TypeDeclaration) {
				continue;
			}
			if (decl instanceof FunctionDeclaration && builtin(decl) != null) {
				continue;
			}
			final Optional<String> found = finder.find(decl);
			if (found.isPresent()) {
				return found;
			}
		}
		return Optional.empty();
	}

	private static String builtin(final Declaration decl) {
		return Boogie2SmtSymbolTable.checkForAttributeDefinedIdentifier(Boogie2SmtSymbolTable.extractAttributes(decl),
				Boogie2SmtSymbolTable.ID_BUILTIN);
	}

	private static boolean mentions(final ASTType type, final Set<String> names) {
		if (type instanceof NamedType) {
			final NamedType named = (NamedType) type;
			if (names.contains(named.getName())) {
				return true;
			}
			for (final ASTType arg : named.getTypeArgs()) {
				if (mentions(arg, names)) {
					return true;
				}
			}
			return false;
		}
		if (type instanceof ArrayType) {
			final ArrayType array = (ArrayType) type;
			for (final ASTType index : array.getIndexTypes()) {
				if (mentions(index, names)) {
					return true;
				}
			}
			return mentions(array.getValueType(), names);
		}
		if (type instanceof StructType) {
			for (final VarList field : ((StructType) type).getFields()) {
				if (mentions(field.getType(), names)) {
					return true;
				}
			}
			return false;
		}
		if (type instanceof PrimitiveType) {
			return false;
		}
		throw new UnsupportedOperationException("Unknown kind of type: " + type.getClass());
	}

	/** Visits every type in a declaration and records the first that is one of the given names. */
	private static final class RegLanTypeFinder extends BoogieVisitor {
		private final Set<String> mRegLanTypes;
		private String mFound;

		RegLanTypeFinder(final Set<String> regLanTypes) {
			mRegLanTypes = regLanTypes;
		}

		Optional<String> find(final Declaration decl) {
			processDeclaration(decl);
			return Optional.ofNullable(mFound);
		}

		@Override
		protected void visit(final NamedType type) {
			if (mFound == null && mRegLanTypes.contains(type.getName())) {
				mFound = type.getName();
			}
		}
	}
}
