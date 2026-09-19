#!/usr/bin/env bash
set -euo pipefail

# Line counts for the formalizations associated with Chapters 3--6.
#
# Usage:
#   ./thesis_word_count.sh
#   ./thesis_word_count.sh -chapter=3
#   ./thesis_word_count.sh -chapter=3,4
#   ./thesis_word_count.sh --help
#
# With no argument, Chapters 3--6 are displayed in summary mode:
# only group totals and chapter totals are shown.
#
# If -chapter=... is supplied, the selected chapters are displayed in
# detailed mode: coqwc shows the count for every file as well as the
# total for every group and chapter.
#
# Run this script from the UniMath/UniMath directory.

usage () {
    cat <<'EOF'
Usage:
  thesis_word_count.sh
  thesis_word_count.sh --chapter=3
  thesis_word_count.sh --chapter=3,4

Valid chapters: 3, 4, 5, 6.

With no argument:
  Show Chapters 3--6 in summary mode.

With --chapter=...:
  Show the selected chapter(s) in detailed mode, including per-file counts.
EOF
}

selected_chapters=(3 4 5 6)
detailed=false

if (($# > 1)); then
    usage >&2
    exit 2
fi

if (($# == 1)); then
    case "$1" in
        --chapter=*)
            IFS=',' read -r -a selected_chapters <<< "${1#--chapter=}"
            detailed=true
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            usage >&2
            exit 2
            ;;
    esac
fi

if ((${#selected_chapters[@]} == 0)); then
    echo "Error: no chapter specified." >&2
    exit 2
fi

for chapter in "${selected_chapters[@]}"; do
    case "$chapter" in
        3|4|5|6) ;;
        *)
            echo "Error: invalid chapter '$chapter'. Valid chapters are 3, 4, 5, and 6." >&2
            exit 2
            ;;
    esac
done

chapter_selected () {
    local wanted="$1"
    local chapter
    for chapter in "${selected_chapters[@]}"; do
        [[ "$chapter" == "$wanted" ]] && return 0
    done
    return 1
}

collect_existing_files () {
    local array_name="$1"
    shift
    local file
    local -n result="$array_name"
    result=()

    for file in "$@"; do
        if [[ -f "$file" ]]; then
            result+=("$file")
        else
            echo "Warning: file not found: $file" >&2
        fi
    done
}

coqwc_totals () {
    local files=("$@")
    coqwc "${files[@]}" |
        awk '
            $4 != "total" && $1 ~ /^[0-9]+$/ {
                spec += $1
                proof += $2
            }
            END { printf "%d %d\n", spec, proof }
        '
}

print_coqwc_without_comments () {
    local files=("$@")
    printf "     statement    proof\n"
    coqwc "${files[@]}" |
        awk '
            $1 ~ /^[0-9]+$/ {
                printf "%9d %8d %s\n", $1, $2, $4
            }
        '
}

print_summary_header () {
    printf "%-64s %10s %10s %10s\n" "Chapter / group" "Statement" "Proof" "Total"
    printf "%-64s %10s %10s %10s\n" \
        "----------------------------------------------------------------" \
        "----------" "----------" "----------"
}

print_summary_row () {
    local title="$1"; shift
    local files=()
    collect_existing_files files "$@"
    if ((${#files[@]})); then
        local spec proof
        read -r spec proof < <(coqwc_totals "${files[@]}")
        printf "%-64s %10d %10d %10d\n" "$title" "$spec" "$proof" "$((spec + proof))"
    else
        printf "%-64s %10s\n" "$title" "no files"
    fi
}

count_detailed () {
    local title="$1"; shift
    local files=()
    collect_existing_files files "$@"
    echo
    echo "================================================================"
    echo "$title"
    echo "================================================================"
    if ((${#files[@]})); then
        print_coqwc_without_comments "${files[@]}"
    else
        echo "No files from this group were found."
    fi
}

count_total_detailed () {
    local title="$1"; shift
    local files=()
    collect_existing_files files "$@"
    echo
    echo "================================================================"
    echo "$title"
    echo "================================================================"
    if ((${#files[@]})); then
        local spec proof
        read -r spec proof < <(coqwc_totals "${files[@]}")
        printf "     statement    proof\n"
        printf "%9d %8d total\n" "$spec" "$proof"
    else
        echo "No files from this group were found."
    fi
}

# ======================================================================
# Chapter 3 — Rezk completion for elementary topoi
# ======================================================================

bicategorical_framework=(
    Bicategories/DisplayedBicats/DisplayedUniversalArrow.v
    Bicategories/DisplayedBicats/DisplayedUniversalArrowOnCat.v
    Bicategories/PseudoFunctors/Examples/BicatOfCatToUnivCat.v
    Bicategories/DisplayedBicats/Examples/DispBicatOnCatToUniv.v
    Bicategories/RezkCompletions/DisplayedRezkCompletions.v
)

# ----------------------------------------------------------------------
# 2. Category-theoretic lifting results (weak equivalences)
# ----------------------------------------------------------------------
#
# These are the 1-categorical lifting results under
# CategoryTheory/WeakEquivalences.  General category-theory files outside
# this directory are deliberately not counted: in several cases the
# Chapter 3 work consisted of additions to pre-existing files, so counting
# the complete files would overstate the size of this formalization.

categorical_weak_equivalences_basic=(
    CategoryTheory/WeakEquivalences/Core.v
    CategoryTheory/WeakEquivalences/Opp.v
    CategoryTheory/WeakEquivalences/Mono.v
)

categorical_finclim=(
    CategoryTheory/WeakEquivalences/Terminal.v
    CategoryTheory/WeakEquivalences/Initial.v
    CategoryTheory/WeakEquivalences/Preservation/Binproducts.v
    CategoryTheory/WeakEquivalences/Preservation/Bincoproducts.v
    CategoryTheory/WeakEquivalences/Preservation/Equalizers.v
    CategoryTheory/WeakEquivalences/Preservation/Pullbacks.v
    CategoryTheory/WeakEquivalences/Creation/BinProducts.v
    CategoryTheory/WeakEquivalences/Creation/Equalizers.v
    CategoryTheory/WeakEquivalences/Creation/Pullbacks.v
    CategoryTheory/WeakEquivalences/Reflection/BinProducts.v
    CategoryTheory/WeakEquivalences/Reflection/BinCoproducts.v
    CategoryTheory/WeakEquivalences/Reflection/Equalizers.v
    CategoryTheory/WeakEquivalences/Reflection/Pullbacks.v
    CategoryTheory/WeakEquivalences/LiftPreservation/BinProducts.v
    CategoryTheory/WeakEquivalences/LiftPreservation/BinCoproducts.v
    CategoryTheory/WeakEquivalences/LiftPreservation/Equalizers.v
    CategoryTheory/WeakEquivalences/LiftPreservation/Pullbacks.v
    CategoryTheory/WeakEquivalences/Coequalizers.v
)

categorical_exponentials=(
    CategoryTheory/Adjunctions/Reflections.v
    CategoryTheory/WeakEquivalences/Preservation/Exponentials.v
    CategoryTheory/WeakEquivalences/Reflection/Exponentials.v
    CategoryTheory/WeakEquivalences/LiftPreservation/Exponentials.v
)

categorical_subobject_classifier=(
    CategoryTheory/WeakEquivalences/Preservation/SubobjectClassifier.v
    CategoryTheory/WeakEquivalences/Reflection/SubobjectClassifier.v
    CategoryTheory/WeakEquivalences/LiftPreservation/SubobjectClassifier.v
)

categorical_arithmetic=(
    CategoryTheory/WeakEquivalences/PNNO.v
)


categorical_results=(
    "${categorical_weak_equivalences_basic[@]}"
    "${categorical_finclim[@]}"
    "${categorical_exponentials[@]}"
    "${categorical_subobject_classifier[@]}"
    "${categorical_arithmetic[@]}"
)

# ----------------------------------------------------------------------
# 3. Bicategorical lifting results for structured categories
# ----------------------------------------------------------------------

bicategorical_structured_results=(
    Bicategories/RezkCompletions/StructuredCats/Terminal.v
    Bicategories/RezkCompletions/StructuredCats/BinProducts.v
    Bicategories/RezkCompletions/StructuredCats/Equalizers.v
    Bicategories/RezkCompletions/StructuredCats/Pullbacks.v
    Bicategories/RezkCompletions/StructuredCats/FiniteLimits.v
    Bicategories/RezkCompletions/StructuredCats/FiniteColimits.v
    Bicategories/RezkCompletions/StructuredCats/Exponentials.v
    Bicategories/RezkCompletions/StructuredCats/SubobjectClassifier.v
    Bicategories/RezkCompletions/StructuredCats/ParameterizedNNO.v
    Bicategories/RezkCompletions/StructuredCats/Topoi.v
)

chapter3=(
    "${bicategorical_framework[@]}"
    "${categorical_results[@]}"
    "${bicategorical_structured_results[@]}"
)

if chapter_selected 3; then
    if $detailed; then
        count_detailed "Chapter 3A — Bicategorical lifting framework" "${bicategorical_framework[@]}"
        count_detailed "Chapter 3B.1 — Category theory: weak equivalences (basic)" "${categorical_weak_equivalences_basic[@]}"
        count_detailed "Chapter 3B.2 — Category theory: finite (co)limits" "${categorical_finclim[@]}"
        count_detailed "Chapter 3B.3 — Category theory: exponentials" "${categorical_exponentials[@]}"
        count_detailed "Chapter 3B.4 — Category theory: subobject classifiers" "${categorical_subobject_classifier[@]}"
        count_detailed "Chapter 3B.5 — Category theory: arithmetic / parameterized NNOs" "${categorical_arithmetic[@]}"
        count_total_detailed "Chapter 3B — TOTAL" "${categorical_results[@]}"
        count_detailed "Chapter 3C — Bicategorical lifting results for structured categories" "${bicategorical_structured_results[@]}"
        count_total_detailed "Chapter 3 — TOTAL" "${chapter3[@]}"
    else
        echo
        echo "Chapter 3"
        print_summary_header
        print_summary_row "Chapter 3 — TOTAL" "${chapter3[@]}"
        print_summary_row "3A — Bicategorical lifting framework" "${bicategorical_framework[@]}"
        print_summary_row "3B.1 — Category theory: weak equivalences (basic)" "${categorical_weak_equivalences_basic[@]}"
        print_summary_row "3B.2 — Category theory: finite (co)limits" "${categorical_finclim[@]}"
        print_summary_row "3B.3 — Category theory: exponentials" "${categorical_exponentials[@]}"
        print_summary_row "3B.4 — Category theory: subobject classifiers" "${categorical_subobject_classifier[@]}"
        print_summary_row "3B.5 — Category theory: arithmetic / parameterized NNOs" "${categorical_arithmetic[@]}"
        print_summary_row "3B — Category-theoretic lifting results" "${categorical_results[@]}"
        print_summary_row "3C — Bicategorical lifting results for structured categories" "${bicategorical_structured_results[@]}"
    fi
fi

# ======================================================================
# Chapter 4 — Univalent monoidal categories
# ======================================================================

ch4_infrastructure=(
    CategoryTheory/DisplayedCats/TotalCategoryFacts.v
)

ch4_rezk_completion=(
    CategoryTheory/Monoidal/RezkCompletion/LiftedTensor.v
    CategoryTheory/Monoidal/RezkCompletion/LiftedTensorUnit.v
    CategoryTheory/Monoidal/RezkCompletion/LiftedUnitors.v
    CategoryTheory/Monoidal/RezkCompletion/LiftedAssociator.v
    CategoryTheory/Monoidal/RezkCompletion/LiftedMonoidal.v
    CategoryTheory/Monoidal/RezkCompletion/MonoidalRezkCompletion.v
)

ch4_univalence=(
    Bicategories/MonoidalCategories/UnivalenceMonCat/UnitLayer.v
    Bicategories/MonoidalCategories/UnivalenceMonCat/TensorLayer.v
    Bicategories/MonoidalCategories/UnivalenceMonCat/TensorUnitLayer.v
    Bicategories/MonoidalCategories/UnivalenceMonCat/AssociatorUnitorsLayer.v
    Bicategories/MonoidalCategories/UnivalenceMonCat/FinalLayer.v
)

ch4_equivalence=(
    Bicategories/MonoidalCategories/UnivalenceMonCat/CurriedMonoidalCategories.v
    Bicategories/MonoidalCategories/UnivalenceMonCat/EquivalenceMonCatCurried.v
    Bicategories/MonoidalCategories/UnivalenceMonCat/EquivalenceWhiskeredCurried.v
)

chapter4=(
    "${ch4_infrastructure[@]}"
    "${ch4_rezk_completion[@]}"
    "${ch4_univalence[@]}"
)

if chapter_selected 4; then
    if $detailed; then
        count_detailed "Chapter 4A — General infrastructure" "${ch4_infrastructure[@]}"
        count_detailed "Chapter 4B — Rezk completion of monoidal categories" "${ch4_rezk_completion[@]}"
        count_detailed "Chapter 4C — Bicategory and univalence of monoidal categories" "${ch4_univalence[@]}"
	count_detailed "Chapter 4D — Equivalence between formulations of monoidal structures" "${ch4_equivalence[@]}"
        count_total_detailed "Chapter 4 — TOTAL" "${chapter4[@]}"
    else
        echo
        echo "Chapter 4"
        print_summary_header
        print_summary_row "Chapter 4 — TOTAL" "${chapter4[@]}"
        print_summary_row "4A — General infrastructure" "${ch4_infrastructure[@]}"
        print_summary_row "4B — Rezk completion of monoidal categories" "${ch4_rezk_completion[@]}"
        print_summary_row "4C — Bicategory and univalence of monoidal categories" "${ch4_univalence[@]}"
	print_summary_row "4D — Equivalence between formulations of monoidal structures" "${ch4_equivalence[@]}"
    fi
fi

# ======================================================================
# Chapter 5 — Displayed monoidal categories for linear logic
# ======================================================================

ch5_displayed_monoidal=(
    CategoryTheory/Monoidal/Displayed/WhiskeredDisplayedBifunctors.v
    CategoryTheory/Monoidal/Displayed/TransportLemmas.v
    CategoryTheory/Monoidal/Displayed/TotalMonoidal.v
    CategoryTheory/Monoidal/Displayed/Symmetric.v
    CategoryTheory/Monoidal/Displayed/SymmetricMonoidalBuilder.v
    CategoryTheory/Monoidal/Displayed/Monoidal.v
    CategoryTheory/Monoidal/Displayed/MonoidalSections.v
)

ch5_comonoids_and_structure=(
    CategoryTheory/Monoidal/WhiskeredBifunctors.v
    CategoryTheory/Monoidal/Comonoids/CartesianAsComonoids.v
    CategoryTheory/Monoidal/Comonoids/Category.v
    CategoryTheory/Monoidal/Comonoids/Tensor.v
    CategoryTheory/Monoidal/Comonoids/Monoidal.v
    CategoryTheory/Monoidal/Comonoids/Symmetric.v
    CategoryTheory/Monoidal/Comonoids/CommComonoidsCartesian.v
    CategoryTheory/Monoidal/Comonoids/MonoidalCartesianBuilder.v
    CategoryTheory/Monoidal/Comonoids/TransportComonoidAlongRetraction.v
    CategoryTheory/Monoidal/Structure/Cartesian.v
    CategoryTheory/Monoidal/Structure/SymmetricDiagonal.v
    CategoryTheory/Monoidal/Structure/Symmetric.v
)

ch5_linear_logic=(
    Semantics/LinearLogic/LafontCategory.v
    Semantics/LinearLogic/LiftingModel.v
    Semantics/LinearLogic/LinearCategoryEilenbergMooreAdjunction.v
    Semantics/LinearLogic/LinearCategory.v
    Semantics/LinearLogic/LinearNonLinear.v
    Semantics/LinearLogic/LinearToLinearNonLinear.v
    Semantics/LinearLogic/RelationalModel.v
)

chapter5=(
    "${ch5_displayed_monoidal[@]}"
    "${ch5_comonoids_and_structure[@]}"
    "${ch5_linear_logic[@]}"
)

if chapter_selected 5; then
    if $detailed; then
        count_detailed "Chapter 5A — Displayed monoidal categories" "${ch5_displayed_monoidal[@]}"
        count_detailed "Chapter 5B — Comonoids and monoidal structure" "${ch5_comonoids_and_structure[@]}"
        count_detailed "Chapter 5C — Categorical semantics of linear logic" "${ch5_linear_logic[@]}"
        count_total_detailed "Chapter 5 — TOTAL" "${chapter5[@]}"
    else
        echo
        echo "Chapter 5"
        print_summary_header
        print_summary_row "Chapter 5 — TOTAL" "${chapter5[@]}"
        print_summary_row "5A — Displayed monoidal categories" "${ch5_displayed_monoidal[@]}"
        print_summary_row "5B — Comonoids and monoidal structure" "${ch5_comonoids_and_structure[@]}"
        print_summary_row "5C — Categorical semantics of linear logic" "${ch5_linear_logic[@]}"
    fi
fi

# ======================================================================
# Chapter 6 — Untyped lambda calculus / representation theorem
# ======================================================================

ch6_algebraic_lambda=(
    AlgebraicTheories/AlgebraicTheories.v
    AlgebraicTheories/AlgebraicTheoryMorphisms.v
    AlgebraicTheories/AlgebraicTheoryCategoryCore.v
    AlgebraicTheories/AlgebraicTheoryCategory.v
    AlgebraicTheories/LambdaTheories.v
    AlgebraicTheories/LambdaTheoryMorphisms.v
    AlgebraicTheories/LambdaTheoryCategoryCore.v
    AlgebraicTheories/LambdaTheoryCategory.v
    AlgebraicTheories/LambdaCalculus.v
    AlgebraicTheories/ReflexiveObjects.v
    AlgebraicTheories/CategoryOfRetracts.v
    AlgebraicTheories/Presheaves.v
)

ch6_presheaves=(
    AlgebraicTheories/PresheafMorphisms.v
    AlgebraicTheories/PresheafCategoryCore.v
    AlgebraicTheories/PresheafCategory.v
    AlgebraicTheories/PresheafEquivalence.v
)

ch6_representation=(
    AlgebraicTheories/AlgebraicTheoryToLawvereTheory.v
    AlgebraicTheories/LambdaTheoryToMonoid.v
    AlgebraicTheories/OriginalRepresentationTheorem.v
    AlgebraicTheories/RepresentationTheorem.v
    AlgebraicTheories/RepresentationTheoremsRelation.v
)

ch6_karoubi=(
    CategoryTheory/Categories/KaroubiEnvelope/Core.v
    CategoryTheory/Categories/KaroubiEnvelope/SetKaroubi.v
    CategoryTheory/Categories/KaroubiEnvelope/UnivalentKaroubi.v
    CategoryTheory/Categories/KaroubiEnvelope/RezkCompletion.v
)

ch6_examples=(
    AlgebraicTheories/Combinators.v
    AlgebraicTheories/Examples/FreeTheory.v
    AlgebraicTheories/Examples/LambdaCalculus.v
    AlgebraicTheories/Examples/EndomorphismTheory.v
    AlgebraicTheories/Examples/Plus1Presheaf.v
)

chapter6=(
    "${ch6_algebraic_lambda[@]}"
    "${ch6_presheaves[@]}"
    "${ch6_representation[@]}"
    "${ch6_karoubi[@]}"
    "${ch6_examples[@]}"
)

if chapter_selected 6; then
    if $detailed; then
        count_detailed "Chapter 6A — Algebraic and lambda theories" "${ch6_algebraic_lambda[@]}"
        count_detailed "Chapter 6B — Presheaves" "${ch6_presheaves[@]}"
        count_detailed "Chapter 6C — Representation theorems" "${ch6_representation[@]}"
        count_detailed "Chapter 6D — Karoubi envelope / idempotent completion" "${ch6_karoubi[@]}"
        count_detailed "Chapter 6E — Examples and combinators" "${ch6_examples[@]}"
        count_total_detailed "Chapter 6 — TOTAL" "${chapter6[@]}"
    else
        echo
        echo "Chapter 6"
        print_summary_header
        print_summary_row "Chapter 6 — TOTAL" "${chapter6[@]}"
        print_summary_row "6A — Algebraic and lambda theories" "${ch6_algebraic_lambda[@]}"
        print_summary_row "6B — Presheaves" "${ch6_presheaves[@]}"
        print_summary_row "6C — Representation theorems" "${ch6_representation[@]}"
        print_summary_row "6D — Karoubi envelope / idempotent completion" "${ch6_karoubi[@]}"
        print_summary_row "6E — Examples and combinators" "${ch6_examples[@]}"
    fi
fi
