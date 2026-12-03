module

/-
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# The stupid truncation: inclusion and projection (back-port to Mathlib v4.31.0)

Mathlib v4.31.0 already contains `HomologicalComplex.stupidTrunc` and its functor, but the
inclusion `ιStupidTrunc` (for `e.IsTruncGE`) and the projection `πStupidTrunc` (for
`e.IsTruncLE`) were still listed as TODO there. This file back-ports those declarations,
together with their supporting lemmas, from Mathlib v4.36.0.

Compared with upstream, the proofs below additionally require the two options
`backward.isDefEq.respectTransparency false` and `backward.defeqAttrib.useBackward true`, because
in v4.31 `HomologicalComplex.stupidTrunc`, `HomologicalComplex.restriction` and
`HomologicalComplex.extend` are not yet `@[implicit_reducible]` (that attribute was only added
in v4.36).
-/

@[expose] public section

open CategoryTheory Category Limits ZeroObject

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

section

variable (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]

lemma congr_stupidTruncXIso {i₁ i₂ : ι} {i' : ι'} (hi₁ : e.f i₁ = i') (hi₂ : e.f i₂ = i') :
    K.stupidTruncXIso e hi₁ = K.stupidTruncXIso e hi₂ := by
  obtain rfl : i₁ = i₂ := e.injective_f (hi₁.trans hi₂.symm)
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The proof `(by subst hi'; rfl)` in `stupidTruncXIso` is *definitionally* `rfl`, but in
v4.31.0 `simp` does not see through the resulting `eqToIso` automatically, so the composition has to
be exposed by `show` first and then closed with `Iso.trans_refl` through `eqToIso_refl`.
(The upstream v4.36 proof is a one-line `simp`; this is the same argument with the simp set spelled
out for the older version.) -/
lemma stupidTruncXIso_rfl (i : ι) :
    K.stupidTruncXIso e (i := i) rfl = (K.restriction e).extendXIso e rfl := by
  show (K.restriction e).extendXIso e rfl ≪≫ eqToIso _ = (K.restriction e).extendXIso e rfl
  simpa using Iso.trans_refl ((K.restriction e).extendXIso e rfl)

variable {K} in
lemma IsStrictlySupportedOutside.stupidTrunc
    {ι'' : Type*} {c'' : ComplexShape ι''} {e' : c''.Embedding c'}
    (hK : K.IsStrictlySupportedOutside e') (e : c.Embedding c') [e.IsRelIff] :
    (K.stupidTrunc e).IsStrictlySupportedOutside e' where
  isZero i'' := by
    by_cases hi'' : ∃ i, e.f i = e'.f i''
    · obtain ⟨i, hi⟩ := hi''
      exact (hK.isZero i'').of_iso (K.stupidTruncXIso e hi)
    · exact isZero_stupidTrunc_X _ _ _ (by tauto)

end

section

variable (K L : HomologicalComplex C c') (φ : K ⟶ L)
  (e : c.Embedding c')

open Classical in
/-- Auxiliary definition for `ιStupidTrunc`. -/
noncomputable def ιStupidTruncf [e.IsRelIff] (i' : ι') : (K.stupidTrunc e).X i' ⟶ K.X i' :=
  if h : ∃ (i : ι), e.f i = i'
  then (K.stupidTruncXIso e h.choose_spec).hom
  else 0

lemma ιStupidTruncf_eq [e.IsRelIff] (i : ι) :
    K.ιStupidTruncf e (e.f i) = ((K.restriction e).extendXIso e rfl).hom := by
  dsimp [ιStupidTruncf]
  rw [dif_pos ⟨i, rfl⟩, congr_stupidTruncXIso _ _ _ rfl, stupidTruncXIso_rfl]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma ιStupidTruncf'_eq [e.IsRelIff] {i : ι} {i' : ι'} (h : e.f i = i') :
    K.ιStupidTruncf e i' = ((K.restriction e).extendXIso e h).hom ≫
      (K.restrictionXIso e h).hom := by
  subst h
  simp [ιStupidTruncf_eq, restrictionXIso]

variable [e.IsTruncGE]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The monomorphism `K.stupidTrunc e ⟶ K` when the embedding `e` of complex shapes
satisfies `e.IsTruncGE`. -/
@[simps -isSimp, stacks 0118 "(1)"]
noncomputable def ιStupidTrunc : K.stupidTrunc e ⟶ K where
  f := K.ιStupidTruncf e
  comm' i' j' hij' := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi'
      obtain ⟨j, rfl⟩ := e.mem_next hij'
      simp [ιStupidTruncf_eq, stupidTrunc, (K.restriction e).extend_d_eq e rfl rfl]
    · exact IsZero.eq_of_src (K.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩)) _ _

lemma isIso_ιStupidTrunc_f {i' : ι'} {i : ι} (h : e.f i = i') :
    IsIso ((K.ιStupidTrunc e).f i') := by
  subst h
  rw [ιStupidTrunc_f, ιStupidTruncf_eq]
  infer_instance

instance (i : ι) : IsIso ((K.ιStupidTrunc e).f (e.f i)) :=
  K.isIso_ιStupidTrunc_f e rfl

instance (i' : ι') : Mono ((K.ιStupidTrunc e).f i') := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    infer_instance
  · exact ⟨fun _ _ _ ↦ (isZero_extend_X _ _ _ (by simpa using hi')).eq_of_tgt ..⟩

instance : Mono (K.ιStupidTrunc e) := mono_of_mono_f _ inferInstance

lemma isIso_ιStupidTrunc_iff :
    IsIso (K.ιStupidTrunc e) ↔ K.IsStrictlySupported e := by
  refine ⟨fun _ ↦ isStrictlySupported_of_iso (asIso (K.ιStupidTrunc e)) e, fun _ ↦ ?_⟩
  have (i' : ι') : IsIso ((K.ιStupidTrunc e).f i') := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi'
      infer_instance
    · apply IsZero.isIso
      all_goals exact isZero_X_of_isStrictlySupported _ e _ (by simpa using hi')
  apply Hom.isIso_of_components

instance [K.IsStrictlySupported e] : IsIso (K.ιStupidTrunc e) := by
  rw [isIso_ιStupidTrunc_iff]
  infer_instance

variable {K L}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma ιStupidTrunc_naturality :
    stupidTruncMap φ e ≫ L.ιStupidTrunc e = K.ιStupidTrunc e ≫ φ := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    simp [ιStupidTrunc, ιStupidTruncf_eq, stupidTruncMap, extendMap_f _ e rfl]
  · apply (K.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩)).eq_of_src

@[reassoc (attr := simp)]
lemma ιStupidTrunc_f_naturality (i' : ι') :
    (stupidTruncMap φ e).f i' ≫ (L.ιStupidTrunc e).f i' = (K.ιStupidTrunc e).f i' ≫ φ.f i' := by
  simp [← comp_f]

end

section

variable (K L : HomologicalComplex C c') (φ : K ⟶ L)
  (e : c.Embedding c')

open Classical in
/-- Auxiliary definition for `πStupidTrunc`. -/
noncomputable def πStupidTruncf [e.IsRelIff] (i' : ι') : K.X i' ⟶ (K.stupidTrunc e).X i' :=
  if h : ∃ (i : ι), e.f i = i'
  then (K.stupidTruncXIso e h.choose_spec).inv
  else 0

lemma πStupidTruncf_eq [e.IsRelIff] (i : ι) :
    K.πStupidTruncf e (e.f i) = ((K.restriction e).extendXIso e rfl).inv := by
  dsimp [πStupidTruncf]
  rw [dif_pos ⟨i, rfl⟩, congr_stupidTruncXIso _ _ _ rfl, stupidTruncXIso_rfl]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma πStupidTruncf_eq' [e.IsRelIff] {i : ι} {i' : ι'} (h : e.f i = i') :
    K.πStupidTruncf e i' = (K.restrictionXIso e h).inv ≫
      ((K.restriction e).extendXIso e h).inv := by
  subst h
  simp [πStupidTruncf_eq, restrictionXIso]

variable [e.IsTruncLE]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The epimorphism `K ⟶ K.stupidTrunc e` when the embedding `e` of complex shapes
satisfies `e.IsTruncLE`. -/
@[simps -isSimp, stacks 0118 "(2)"]
noncomputable def πStupidTrunc : K ⟶ K.stupidTrunc e where
  f := K.πStupidTruncf e
  comm' i' j' hij' := by
    by_cases hj' : ∃ j, e.f j = j'
    · obtain ⟨j, rfl⟩ := hj'
      obtain ⟨i, rfl⟩ := e.mem_prev hij'
      simp [πStupidTruncf_eq, stupidTrunc, (K.restriction e).extend_d_eq e rfl rfl]
    · exact IsZero.eq_of_tgt (K.isZero_stupidTrunc_X e j' (fun j hj => hj' ⟨j, hj⟩)) _ _

lemma isIso_πStupidTrunc_f {i' : ι'} {i : ι} (h : e.f i = i') :
    IsIso ((K.πStupidTrunc e).f i') := by
  subst h
  rw [πStupidTrunc_f, πStupidTruncf_eq]
  infer_instance

instance (i : ι) : IsIso ((K.πStupidTrunc e).f (e.f i)) :=
  K.isIso_πStupidTrunc_f e rfl

instance (i' : ι') : Epi ((K.πStupidTrunc e).f i') := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    infer_instance
  · exact ⟨fun _ _ _ ↦ (isZero_extend_X _ _ _ (by simpa using hi')).eq_of_src ..⟩

instance : Epi (K.πStupidTrunc e) := epi_of_epi_f _ inferInstance

lemma isIso_πStupidTrunc_iff :
    IsIso (K.πStupidTrunc e) ↔ K.IsStrictlySupported e := by
  refine ⟨fun _ ↦ isStrictlySupported_of_iso (asIso (K.πStupidTrunc e)).symm e, fun _ ↦ ?_⟩
  have (i' : ι') : IsIso ((K.πStupidTrunc e).f i') := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi'
      infer_instance
    · apply IsZero.isIso
      all_goals exact isZero_X_of_isStrictlySupported _ e _ (by simpa using hi')
  apply Hom.isIso_of_components

instance [K.IsStrictlySupported e] : IsIso (K.πStupidTrunc e) := by
  rw [isIso_πStupidTrunc_iff]
  infer_instance

variable {K L}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma πStupidTrunc_naturality :
    K.πStupidTrunc e ≫ stupidTruncMap φ e = φ ≫ L.πStupidTrunc e := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    simp [πStupidTrunc, πStupidTruncf_eq, stupidTruncMap, extendMap_f _ e rfl]
  · exact IsZero.eq_of_tgt (L.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩)) _ _

@[reassoc (attr := simp)]
lemma πStupidTrunc_f_naturality (i' : ι') :
    (K.πStupidTrunc e).f i' ≫ (stupidTruncMap φ e).f i' = φ.f i' ≫ (L.πStupidTrunc e).f i' := by
  simp [← comp_f]

end

end HomologicalComplex

namespace ComplexShape.Embedding

variable (e : Embedding c c') (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

/-- When `e : Embedding c c'` satisfies `[e.IsTruncGE]`, this is the natural
transformation `K.ιStupidTrunc e : K.stupidTrunc e ⟶ K` for all `K : HomologicalComplex C c'`. -/
@[simps]
noncomputable def ιStupidTruncNatTrans [e.IsTruncGE] :
    e.stupidTruncFunctor C ⟶ 𝟭 _ where
  app K := K.ιStupidTrunc e
  naturality {X Y} f := HomologicalComplex.ιStupidTrunc_naturality (K := X) (L := Y) (φ := f) e

/-- When `e : Embedding c c'` satisfies `[e.IsTruncLE]`, this is the natural
transformation `K.πStupidTrunc e : K ⟶ K.stupidTrunc e` for all `K : HomologicalComplex C c'`. -/
@[simps]
noncomputable def πStupidTruncNatTrans [e.IsTruncLE] :
    𝟭 _ ⟶ e.stupidTruncFunctor C where
  app K := K.πStupidTrunc e
  naturality {X Y} f := (HomologicalComplex.πStupidTrunc_naturality (K := X) (L := Y) (φ := f) e).symm

end ComplexShape.Embedding