Require Import UniMath.Foundations.All.
Require Import UniMath.MoreFoundations.All.

Require Import UniMath.CategoryTheory.Core.Categories.
Require Import UniMath.CategoryTheory.Core.Univalence.
Require Import UniMath.CategoryTheory.Monoidal.Categories.

Require Import UniMath.Bicategories.Core.Bicat.
Require Import UniMath.Bicategories.Core.Examples.BicatOfCats.
Require Import UniMath.Bicategories.Core.Examples.BicatOfUnivCats.
Require Import UniMath.Bicategories.DisplayedBicats.DispBicat.

Require Import
  UniMath.Bicategories.MonoidalCategories.BicatOfWhiskeredMonCats.
Require Import
  UniMath.Bicategories.MonoidalCategories.UnivalenceMonCat.FinalLayer.
Require Import
  UniMath.Bicategories.MonoidalCategories.UnivalenceMonCat.EquivalenceMonCatCurried.
Require Import
  UniMath.Bicategories.MonoidalCategories.UnivalenceMonCat.EquivalenceWhiskeredCurried.

Local Open Scope cat.
Local Open Scope mor_disp_scope.
Local Open Scope bicategory_scope.

Import Bicat.Notations.
Import DispBicat.Notations.

Definition full_equivalence
           (C : bicat_of_univ_cats)
  :=
    (cmon_equiv_wmon (ucat C)
       ∘ cmon_structure_equiv_layer C)%weq.
