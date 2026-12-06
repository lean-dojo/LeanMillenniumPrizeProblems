import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.Computable
import Problems.PVersusNP.Millennium

/-!
# Closure of polynomial-time TM2 computability under composition

This file proves `Millennium.ClayPVersusNP.Support.PolynomialTimeComputableComposition`, the
machine-model hypothesis that `Problems/PVersusNP/Millennium.lean` takes for the easy inclusion
`P ⊆ NP`, and derives that inclusion with no extra hypothesis.

## Construction

Given machines `F` (for `f`) and `G` (for `g`), the composite machine `compTM` has F's stacks,
G's stacks and one temporary stack. It runs F with every `halt` replaced by a jump to a transfer
loop, moves F's output onto G's input stack through the temporary stack (two reversals keep the
order), then runs G. F's halting configuration has every non-output stack empty and its state
reset, so G starts from exactly its initial configuration. If the intermediate alphabet is empty,
the transfer loops are replaced by a direct jump (F's output is then necessarily empty).

## Main results

* `Millennium.TM2Composition.Embedding.run_sim`: running an embedded program step by step.
* `Millennium.TM2Composition.transfer_run`: the transfer loop.
* `Millennium.TM2Composition.TM2ComputableInPolyTime.comp'`: polynomial-time functions compose
  (any finite intermediate alphabet). Time bound: `p_g ∘ (X + C·p_f) + 2(X + C·p_f) + 2 + p_f`,
  where `C` bounds the pushes in one block of F's program.
* `Millennium.ClayPVersusNP.Support.polynomialTimeComputableComposition`: the hypothesis of
  `Millennium.lean`, proved.
* `Millennium.PolynomialTimeContainedInNondeterministicPolynomialTime.unconditional`: `P ⊆ NP`.
-/

namespace Millennium.TM2Composition

open Turing

variable {K K' : Type} [DecidableEq K] [DecidableEq K']
variable {Γ : K → Type} {Γ' : K' → Type}
variable {Λ Λ' σ σ' : Type}

/-- How a small machine's stacks, symbols and state sit inside a larger machine.
`get`/`set` form a lawful lens on the state. -/
structure Embedding (Γ : K → Type) (Γ' : K' → Type) (σ σ' : Type) where
  stk : K → K'
  stk_inj : Function.Injective stk
  sym : ∀ k, Γ k ≃ Γ' (stk k)
  get : σ' → σ
  set : σ' → σ → σ'
  get_set : ∀ s v, get (set s v) = v
  set_get : ∀ s, set s (get s) = s
  set_set : ∀ s v w, set (set s v) w = set s w

namespace Embedding

variable (e : Embedding Γ Γ' σ σ')

/-- Read the small machine's stacks out of the large machine's stacks. -/
def proj (S' : ∀ k', List (Γ' k')) : ∀ k, List (Γ k) :=
  fun k => (S' (e.stk k)).map (e.sym k).symm

/-- Translate one statement. Labels go through `lab`; every `halt` becomes `onHalt`
(for phase 1 of the composite machine this is `goto T1`). -/
def mapStmt (lab : Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ') :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (e.stk k) (fun s => e.sym k (f (e.get s))) (mapStmt lab onHalt q)
  | .peek k f q =>
      .peek (e.stk k) (fun s o => e.set s (f (e.get s) (o.map (e.sym k).symm)))
        (mapStmt lab onHalt q)
  | .pop k f q =>
      .pop (e.stk k) (fun s o => e.set s (f (e.get s) (o.map (e.sym k).symm)))
        (mapStmt lab onHalt q)
  | .load a q => .load (fun s => e.set s (a (e.get s))) (mapStmt lab onHalt q)
  | .branch p q₁ q₂ => .branch (fun s => p (e.get s)) (mapStmt lab onHalt q₁) (mapStmt lab onHalt q₂)
  | .goto l => .goto (fun s => lab (l (e.get s)))
  | .halt => onHalt

/-- Projection commutes with updating an embedded stack. -/
theorem proj_update (S' : ∀ k', List (Γ' k')) (k : K) (L : List (Γ k)) :
    e.proj (Function.update S' (e.stk k) (L.map (e.sym k))) =
      Function.update (e.proj S') k L := by
  funext k₂
  by_cases h : k₂ = k
  · subst h
    simp [proj, List.map_map]
  · have h' : e.stk k₂ ≠ e.stk k := e.stk_inj.ne h
    simp [proj, Function.update_of_ne h, Function.update_of_ne h']

omit [DecidableEq K] in
/-- Updating an embedded stack leaves stacks outside the embedding untouched. -/
theorem update_frame (S' : ∀ k', List (Γ' k')) (k : K) (x : List (Γ' (e.stk k))) (k' : K')
    (hk' : ∀ k₀, e.stk k₀ ≠ k') : Function.update S' (e.stk k) x k' = S' k' :=
  Function.update_of_ne (fun h => hk' k h.symm) _ _

omit [DecidableEq K] [DecidableEq K'] in
/-- `head?` commutes with projection. -/
theorem head?_proj (S' : ∀ k', List (Γ' k')) (k : K) :
    (e.proj S' k).head? = (S' (e.stk k)).head?.map (e.sym k).symm := by
  simp [proj, List.head?_map]

/-- One-block simulation, `goto` case: if the small machine's block ends in `goto`,
the translated block ends in the translated `goto`, the state is updated through the lens,
the small machine's stacks are updated as in the small machine, and every other stack of the
large machine is untouched. -/
theorem stepAux_mapStmt_goto (lab : Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ')
    (q : TM2.Stmt Γ Λ σ) (v : σ') (S' : ∀ k', List (Γ' k'))
    {l : Λ} {w : σ} {T : ∀ k, List (Γ k)}
    (h : TM2.stepAux q (e.get v) (e.proj S') = ⟨some l, w, T⟩) :
    ∃ S'' : ∀ k', List (Γ' k'),
      TM2.stepAux (e.mapStmt lab onHalt q) v S' = ⟨some (lab l), e.set v w, S''⟩ ∧
      e.proj S'' = T ∧
      ∀ k', (∀ k, e.stk k ≠ k') → S'' k' = S' k' := by
  induction q generalizing v S' with
  | push k f q ih =>
    have hp := e.proj_update S' k (f (e.get v) :: e.proj S' k)
    simp only [TM2.stepAux] at h
    rw [← hp] at h
    obtain ⟨S'', h1, h2, h3⟩ := ih v _ h
    refine ⟨S'', ?_, h2, fun k' hk' => ?_⟩
    · simp only [mapStmt, TM2.stepAux]
      convert h1 using 3
      simp [proj, List.map_map]
    · rw [h3 k' hk', e.update_frame]; exact hk'
  | peek k f q ih =>
    simp only [TM2.stepAux] at h
    rw [e.head?_proj] at h
    have h' := e.get_set v (f (e.get v) ((S' (e.stk k)).head?.map (e.sym k).symm))
    rw [← h'] at h
    obtain ⟨S'', h1, h2, h3⟩ := ih _ S' h
    refine ⟨S'', ?_, h2, h3⟩
    simp only [mapStmt, TM2.stepAux]
    rw [h1, e.set_set]
  | pop k f q ih =>
    simp only [TM2.stepAux] at h
    rw [e.head?_proj] at h
    have hp := e.proj_update S' k (e.proj S' k).tail
    have h' := e.get_set v (f (e.get v) ((S' (e.stk k)).head?.map (e.sym k).symm))
    rw [← h', ← hp] at h
    obtain ⟨S'', h1, h2, h3⟩ := ih _ _ h
    refine ⟨S'', ?_, h2, fun k' hk' => ?_⟩
    · rw [e.set_set] at h1
      simp only [mapStmt, TM2.stepAux]
      convert h1 using 3
      simp [proj, List.map_map, List.map_tail]
    · rw [h3 k' hk', e.update_frame]; exact hk'
  | load a q ih =>
    simp only [TM2.stepAux] at h
    rw [← e.get_set v (a (e.get v))] at h
    obtain ⟨S'', h1, h2, h3⟩ := ih _ S' h
    refine ⟨S'', ?_, h2, h3⟩
    simp only [mapStmt, TM2.stepAux]
    rw [h1, e.set_set]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux] at h
    cases hp : p (e.get v)
    · rw [hp] at h
      obtain ⟨S'', h1, h2, h3⟩ := ih₂ v S' h
      exact ⟨S'', by simp only [mapStmt, TM2.stepAux, hp]; exact h1, h2, h3⟩
    · rw [hp] at h
      obtain ⟨S'', h1, h2, h3⟩ := ih₁ v S' h
      exact ⟨S'', by simp only [mapStmt, TM2.stepAux, hp]; exact h1, h2, h3⟩
  | goto g =>
    simp only [TM2.stepAux, TM2.Cfg.mk.injEq, Option.some.injEq] at h
    obtain ⟨hl, hw, hT⟩ := h
    refine ⟨S', ?_, hT, fun _ _ => rfl⟩
    simp only [mapStmt, TM2.stepAux, hl, ← hw, e.set_get]
  | halt =>
    simp [TM2.stepAux] at h

/-- One-block simulation, `halt` case: the translated block runs `onHalt` from the
correspondingly updated configuration. -/
theorem stepAux_mapStmt_halt (lab : Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ')
    (q : TM2.Stmt Γ Λ σ) (v : σ') (S' : ∀ k', List (Γ' k'))
    {w : σ} {T : ∀ k, List (Γ k)}
    (h : TM2.stepAux q (e.get v) (e.proj S') = ⟨none, w, T⟩) :
    ∃ S'' : ∀ k', List (Γ' k'),
      TM2.stepAux (e.mapStmt lab onHalt q) v S' = TM2.stepAux onHalt (e.set v w) S'' ∧
      e.proj S'' = T ∧
      ∀ k', (∀ k, e.stk k ≠ k') → S'' k' = S' k' := by
  induction q generalizing v S' with
  | push k f q ih =>
    have hp := e.proj_update S' k (f (e.get v) :: e.proj S' k)
    simp only [TM2.stepAux] at h
    rw [← hp] at h
    obtain ⟨S'', h1, h2, h3⟩ := ih v _ h
    refine ⟨S'', ?_, h2, fun k' hk' => ?_⟩
    · simp only [mapStmt, TM2.stepAux]
      convert h1 using 3
      simp [proj, List.map_map]
    · rw [h3 k' hk', e.update_frame]; exact hk'
  | peek k f q ih =>
    simp only [TM2.stepAux] at h
    rw [e.head?_proj] at h
    have h' := e.get_set v (f (e.get v) ((S' (e.stk k)).head?.map (e.sym k).symm))
    rw [← h'] at h
    obtain ⟨S'', h1, h2, h3⟩ := ih _ S' h
    refine ⟨S'', ?_, h2, h3⟩
    simp only [mapStmt, TM2.stepAux]
    rw [h1, e.set_set]
  | pop k f q ih =>
    simp only [TM2.stepAux] at h
    rw [e.head?_proj] at h
    have hp := e.proj_update S' k (e.proj S' k).tail
    have h' := e.get_set v (f (e.get v) ((S' (e.stk k)).head?.map (e.sym k).symm))
    rw [← h', ← hp] at h
    obtain ⟨S'', h1, h2, h3⟩ := ih _ _ h
    refine ⟨S'', ?_, h2, fun k' hk' => ?_⟩
    · rw [e.set_set] at h1
      simp only [mapStmt, TM2.stepAux]
      convert h1 using 3
      simp [proj, List.map_map, List.map_tail]
    · rw [h3 k' hk', e.update_frame]; exact hk'
  | load a q ih =>
    simp only [TM2.stepAux] at h
    rw [← e.get_set v (a (e.get v))] at h
    obtain ⟨S'', h1, h2, h3⟩ := ih _ S' h
    refine ⟨S'', ?_, h2, h3⟩
    simp only [mapStmt, TM2.stepAux]
    rw [h1, e.set_set]
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux] at h
    cases hp : p (e.get v)
    · rw [hp] at h
      obtain ⟨S'', h1, h2, h3⟩ := ih₂ v S' h
      exact ⟨S'', by simp only [mapStmt, TM2.stepAux, hp]; exact h1, h2, h3⟩
    · rw [hp] at h
      obtain ⟨S'', h1, h2, h3⟩ := ih₁ v S' h
      exact ⟨S'', by simp only [mapStmt, TM2.stepAux, hp]; exact h1, h2, h3⟩
  | goto g =>
    simp [TM2.stepAux] at h
  | halt =>
    simp only [TM2.stepAux, TM2.Cfg.mk.injEq] at h
    obtain ⟨-, hw, hT⟩ := h
    refine ⟨S', ?_, hT, fun _ _ => rfl⟩
    simp only [mapStmt, ← hw, e.set_get]

/-! ### Simulation of an embedded program -/

/-- `c'` (a configuration of the large machine) represents `c` (of the small machine),
relative to a fixed outside state `v₀` and fixed outside stacks `S₀`. -/
def Rel (lab : Λ → Λ') (v₀ : σ') (S₀ : ∀ k', List (Γ' k'))
    (c : TM2.Cfg Γ Λ σ) (c' : TM2.Cfg Γ' Λ' σ') : Prop :=
  c'.l = c.l.map lab ∧ c'.var = e.set v₀ c.var ∧ e.proj c'.stk = c.stk ∧
    ∀ k', (∀ k, e.stk k ≠ k') → c'.stk k' = S₀ k'

/-- One running step of the small machine is matched by one step of the large machine,
whose program at `lab l` is the translated block. -/
theorem step_sim (lab : Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ')
    (M : Λ → TM2.Stmt Γ Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (lab l) = e.mapStmt lab onHalt (M l))
    (v₀ : σ') (S₀ : ∀ k', List (Γ' k'))
    {c : TM2.Cfg Γ Λ σ} {c' : TM2.Cfg Γ' Λ' σ'} (hc : e.Rel lab v₀ S₀ c c')
    {c₂ : TM2.Cfg Γ Λ σ} (hstep : TM2.step M c = some c₂) (hrun : c₂.l.isSome) :
    ∃ c₂', TM2.step M' c' = some c₂' ∧ e.Rel lab v₀ S₀ c₂ c₂' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  obtain ⟨hl, hv, hS, hF⟩ := hc
  simp only at hl hv hS hF
  cases l with
  | none => simp [TM2.step] at hstep
  | some l =>
    simp only [TM2.step, Option.some.injEq] at hstep
    obtain ⟨l₂, w, T⟩ := c₂
    cases l₂ with
    | none => simp at hrun
    | some l₂ =>
      have h : TM2.stepAux (M l) (e.get v') (e.proj S') = ⟨some l₂, w, T⟩ := by
        rw [hv, e.get_set, hS]; exact hstep
      obtain ⟨S'', h1, h2, h3⟩ := e.stepAux_mapStmt_goto lab onHalt (M l) v' S' h
      refine ⟨⟨some (lab l₂), e.set v₀ w, S''⟩, ?_, rfl, rfl, h2, fun k' hk' => ?_⟩
      · simp only [Option.map_some] at hl
        subst hl
        simp only [TM2.step, hM]
        rw [h1, hv, e.set_set]
      · show S'' k' = S₀ k'
        rw [h3 k' hk', hF k' hk']

/-- The halting step: when the small machine's block halts, the large machine runs `onHalt`
from the matching configuration. -/
theorem step_sim_halt (lab : Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ')
    (M : Λ → TM2.Stmt Γ Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (lab l) = e.mapStmt lab onHalt (M l))
    (v₀ : σ') (S₀ : ∀ k', List (Γ' k'))
    {c : TM2.Cfg Γ Λ σ} {c' : TM2.Cfg Γ' Λ' σ'} (hc : e.Rel lab v₀ S₀ c c')
    {c₂ : TM2.Cfg Γ Λ σ} (hstep : TM2.step M c = some c₂) (hhalt : c₂.l = none) :
    ∃ S'' : ∀ k', List (Γ' k'),
      TM2.step M' c' = some (TM2.stepAux onHalt (e.set v₀ c₂.var) S'') ∧
      e.proj S'' = c₂.stk ∧ ∀ k', (∀ k, e.stk k ≠ k') → S'' k' = S₀ k' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  obtain ⟨hl, hv, hS, hF⟩ := hc
  simp only at hl hv hS hF
  cases l with
  | none => simp [TM2.step] at hstep
  | some l =>
    simp only [TM2.step, Option.some.injEq] at hstep
    obtain ⟨l₂, w, T⟩ := c₂
    simp only at hhalt
    subst hhalt
    have h : TM2.stepAux (M l) (e.get v') (e.proj S') = ⟨none, w, T⟩ := by
      rw [hv, e.get_set, hS]; exact hstep
    obtain ⟨S'', h1, h2, h3⟩ := e.stepAux_mapStmt_halt lab onHalt (M l) v' S' h
    refine ⟨S'', ?_, h2, fun k' hk' => ?_⟩
    · simp only [Option.map_some] at hl
      subst hl
      simp only [TM2.step, hM]
      rw [h1, hv, e.set_set]
    · rw [h3 k' hk', hF k' hk']

/-- Iterating from a halted configuration stays put (`step` returns `none`). -/
theorem iterate_halted (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) (hc : c.l = none) (n : ℕ) :
    (flip bind (TM2.step M))^[n + 1] (some c) = none := by
  induction n with
  | zero =>
    obtain ⟨l, v, S⟩ := c
    simp only at hc
    subst hc
    simp [flip, TM2.step]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- Iterating from `none` stays `none`. -/
theorem iterate_none {τ : Type*} (f : τ → Option τ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm

/-- Multi-step simulation: if the small machine, started from a running configuration `c`,
reaches a halted configuration `cH` after `n` iterations, then the large machine reaches the
matching `onHalt` configuration after exactly `n` iterations. -/
theorem run_sim (lab : Λ → Λ') (onHalt : TM2.Stmt Γ' Λ' σ')
    (M : Λ → TM2.Stmt Γ Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (lab l) = e.mapStmt lab onHalt (M l))
    (v₀ : σ') (S₀ : ∀ k', List (Γ' k')) :
    ∀ (n : ℕ) (c : TM2.Cfg Γ Λ σ) (c' : TM2.Cfg Γ' Λ' σ') (cH : TM2.Cfg Γ Λ σ),
      e.Rel lab v₀ S₀ c c' → c.l.isSome →
      (flip bind (TM2.step M))^[n] (some c) = some cH → cH.l = none →
      ∃ S'' : ∀ k', List (Γ' k'),
        (flip bind (TM2.step M'))^[n] (some c') =
          some (TM2.stepAux onHalt (e.set v₀ cH.var) S'') ∧
        e.proj S'' = cH.stk ∧ ∀ k', (∀ k, e.stk k ≠ k') → S'' k' = S₀ k' := by
  intro n
  induction n with
  | zero =>
    intro c c' cH _ hrun hit hH
    simp only [Function.iterate_zero, id, Option.some.injEq] at hit
    subst hit
    simp [hH] at hrun
  | succ n ih =>
    intro c c' cH hc hrun hit hH
    rw [Function.iterate_succ_apply] at hit ⊢
    change (flip bind (TM2.step M))^[n] (TM2.step M c) = some cH at hit
    change ∃ S'', (flip bind (TM2.step M'))^[n] (TM2.step M' c') = _ ∧ _ at *
    cases hs : TM2.step M c with
    | none =>
      rw [hs] at hit
      rw [Embedding.iterate_none] at hit
      cases hit
    | some c₂ =>
      rw [hs] at hit
      cases hl₂ : c₂.l with
      | some l₂ =>
        obtain ⟨c₂', hs', hc₂⟩ := e.step_sim lab onHalt M M' hM v₀ S₀ hc hs (by simp [hl₂])
        rw [hs']
        exact ih c₂ c₂' cH hc₂ (by simp [hl₂]) hit hH
      | none =>
        cases n with
        | zero =>
          simp only [Function.iterate_zero, id, Option.some.injEq] at hit
          subst hit
          obtain ⟨S'', hs', h2, h3⟩ := e.step_sim_halt lab onHalt M M' hM v₀ S₀ hc hs hl₂
          exact ⟨S'', by rw [hs']; rfl, h2, h3⟩
        | succ m =>
          rw [iterate_halted M c₂ hl₂ m] at hit
          cases hit

end Embedding

/-! ### The transfer loop -/

section Transfer

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- One block of the transfer loop at label `T`: pop a symbol from `src` into the state's
slot; if there was one, push its converted copy onto `dst` and loop, otherwise go to `next`.
`d` is only a placeholder for the (unreachable) empty-slot push. -/
def transferBlock (src dst : K) (conv : Γ src → Γ dst) (d : Γ dst)
    (slot : σ → Option (Γ src)) (put : σ → Option (Γ src) → σ) (T next : Λ) :
    TM2.Stmt Γ Λ σ :=
  .pop src (fun s o => put s o)
    (.branch (fun s => (slot s).isSome)
      (.push dst (fun s => (slot s).elim d conv) (.goto fun _ => T))
      (.goto fun _ => next))

theorem transfer_run (src dst : K) (hsd : src ≠ dst) (conv : Γ src → Γ dst) (d : Γ dst)
    (slot : σ → Option (Γ src)) (put : σ → Option (Γ src) → σ)
    (slot_put : ∀ s o, slot (put s o) = o) (put_put : ∀ s o o', put (put s o) o' = put s o')
    (T next : Λ) (M : Λ → TM2.Stmt Γ Λ σ)
    (hM : M T = transferBlock src dst conv d slot put T next) :
    ∀ (L : List (Γ src)) (v : σ) (S : ∀ k, List (Γ k)), S src = L →
      (flip bind (TM2.step M))^[L.length + 1] (some ⟨some T, v, S⟩) =
        some ⟨some next, put v none,
          Function.update (Function.update S src []) dst ((L.map conv).reverse ++ S dst)⟩ := by
  intro L
  induction L with
  | nil =>
    intro v S hS
    rw [List.length_nil, zero_add, Function.iterate_one]
    show some (TM2.stepAux (M T) v S) = _
    rw [hM]
    simp only [transferBlock, TM2.stepAux, hS, List.head?_nil, slot_put, Option.isSome_none,
      cond_false, List.map_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext k
    by_cases hk : k = dst
    · subst hk; simp [Function.update_of_ne hsd.symm]
    · by_cases hk' : k = src
      · subst hk'; simp [Function.update_of_ne hsd]
      · simp [Function.update_of_ne hk, Function.update_of_ne hk']
  | cons x L ih =>
    intro v S hS
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (TM2.step M) (some ⟨some T, v, S⟩) =
        some ⟨some T, put v (some x),
          Function.update (Function.update S src L) dst (conv x :: S dst)⟩ := by
      show some (TM2.stepAux (M T) v S) = _
      rw [hM]
      simp only [transferBlock, TM2.stepAux, hS,
        List.head?_cons, List.tail_cons, slot_put, Option.isSome_some, cond_true,
        Option.elim_some, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      congr 1
      simp [Function.update_of_ne hsd.symm]
    rw [h1, ih (put v (some x)) _ (by simp [Function.update_of_ne hsd])]
    simp only [put_put, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext k
    by_cases hk : k = dst
    · subst hk
      simp
    · by_cases hk' : k = src
      · subst hk'; simp [Function.update_of_ne hsd]
      · simp [Function.update_of_ne hk, Function.update_of_ne hk']

end Transfer

/-! ### The composite machine -/

section Composite

open Turing

variable (F G : FinTM2) [Fintype (F.Γ F.k₁)]

/-- Stacks of the composite: F's stacks, G's stacks, and one temporary stack. -/
abbrev CK := F.K ⊕ G.K ⊕ Unit

/-- Stack alphabets of the composite. The temporary stack uses F's output alphabet. -/
abbrev CΓ : CK F G → Type := Sum.elim F.Γ (Sum.elim G.Γ (fun _ => F.Γ F.k₁))

/-- Labels: F's labels, G's labels, and the two transfer loops (0 = F-output to tmp,
1 = tmp to G-input). -/
abbrev CΛ := F.Λ ⊕ G.Λ ⊕ Fin 2

/-- Internal state: F's state, G's state, and one slot for a symbol in transit. -/
abbrev Cσ := F.σ × G.σ × Option (F.Γ F.k₁)

/-- Embedding of F (phase 1). -/
def embF : Embedding F.Γ (CΓ F G) F.σ (Cσ F G) where
  stk := Sum.inl
  stk_inj := Sum.inl_injective
  sym _ := Equiv.refl _
  get s := s.1
  set s a := (a, s.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Embedding of G (phase 3). -/
def embG : Embedding G.Γ (CΓ F G) G.σ (Cσ F G) where
  stk k := Sum.inr (Sum.inl k)
  stk_inj _ _ h := by simpa using h
  sym _ := Equiv.refl _
  get s := s.2.1
  set s b := (s.1, b, s.2.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Label translations. -/
def labF : F.Λ → CΛ F G := Sum.inl
def labG : G.Λ → CΛ F G := fun l => Sum.inr (Sum.inl l)
def labT (i : Fin 2) : CΛ F G := Sum.inr (Sum.inr i)

/-- The composite program. `conv` turns F's output symbols into G's input symbols, and `d`
is a placeholder output symbol (the intermediate alphabet is assumed nonempty here). -/
def compProg (conv : F.Γ F.k₁ → G.Γ G.k₀) (d : Option (F.Γ F.k₁)) :
    CΛ F G → TM2.Stmt (CΓ F G) (CΛ F G) (Cσ F G)
  | Sum.inl l => (embF F G).mapStmt (labF F G) (.goto fun _ => labT F G 0) (F.m l)
  | Sum.inr (Sum.inl l) => (embG F G).mapStmt (labG F G) .halt (G.m l)
  | Sum.inr (Sum.inr 0) =>
      match d with
      | some d =>
        transferBlock (Γ := CΓ F G) (Sum.inl F.k₁) (Sum.inr (Sum.inr ())) id d
          (fun s => s.2.2) (fun s o => (s.1, s.2.1, o)) (labT F G 0) (labT F G 1)
      | none => .goto fun _ => labG F G G.main
  | Sum.inr (Sum.inr 1) =>
      match d with
      | some d =>
        transferBlock (Γ := CΓ F G) (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl G.k₀)) conv (conv d)
          (fun s => s.2.2) (fun s o => (s.1, s.2.1, o)) (labT F G 1) (labG F G G.main)
      | none => .goto fun _ => labG F G G.main

/-- The composite machine, bundled. Input stack: F's input. Output stack: G's output. -/
def compTM (conv : F.Γ F.k₁ → G.Γ G.k₀) (d : Option (F.Γ F.k₁)) : FinTM2 :=
  haveI := F.kDecidableEq; haveI := G.kDecidableEq
  haveI := F.kFin; haveI := G.kFin; haveI := F.ΛFin; haveI := G.ΛFin
  haveI := F.σFin; haveI := G.σFin
  { K := CK F G
    k₀ := Sum.inl F.k₀
    k₁ := Sum.inr (Sum.inl G.k₁)
    Γ := CΓ F G
    Λ := CΛ F G
    main := Sum.inl F.main
    σ := Cσ F G
    initialState := (F.initialState, G.initialState, none)
    Γk₀Fin := F.Γk₀Fin
    m := compProg F G conv d }

/-! ### Correctness of the composite machine -/

theorem initList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = @Function.update _ _ tm.kDecidableEq (fun _ => []) tm.k₀ s := by
  letI := tm.kDecidableEq
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, h]

theorem haltList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = @Function.update _ _ tm.kDecidableEq (fun _ => []) tm.k₁ s := by
  letI := tm.kDecidableEq
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp [haltList]
  · simp [haltList, h]

/-- Phase 1 starts in step: the composite's initial configuration represents F's. -/
theorem start_rel (conv : F.Γ F.k₁ → G.Γ G.k₀) (d : Option (F.Γ F.k₁)) (lin : List (F.Γ F.k₀)) :
    (embF F G).Rel (labF F G) (F.initialState, G.initialState, none) (fun _ => [])
      (initList F lin) (initList (compTM F G conv d) lin) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · funext k
    simp only [Embedding.proj, initList_stk]
    by_cases h : k = F.k₀
    · subst h
      simp [compTM, embF]
      exact List.map_id' lin
    · simp [compTM, embF, Function.update_of_ne h]
  · intro k' hk'
    have h' : k' ≠ Sum.inl F.k₀ := fun e => hk' F.k₀ (by simp [embF, e])
    simp only [initList_stk]
    exact Function.update_of_ne h' _ _

/-- Phase 1: if F maps `lin` to `lmid` in `n` iterations, the composite reaches the first
transfer label in `n` iterations, with `lmid` on F's output stack and every other stack empty. -/
theorem phase1 (conv : F.Γ F.k₁ → G.Γ G.k₀) (d : Option (F.Γ F.k₁)) (lin : List (F.Γ F.k₀))
    (lmid : List (F.Γ F.k₁)) (n : ℕ)
    (hF : (flip bind F.step)^[n] (some (initList F lin)) = some (haltList F lmid)) :
    (flip bind (compTM F G conv d).step)^[n] (some (initList (compTM F G conv d) lin)) =
      some ⟨some (labT F G 0), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => []) (Sum.inl F.k₁) lmid⟩ := by
  obtain ⟨S'', h1, h2, h3⟩ := (embF F G).run_sim (labF F G) (.goto fun _ => labT F G 0)
    F.m (compProg F G conv d) (fun _ => rfl) (F.initialState, G.initialState, none)
    (fun _ => []) n (initList F lin) (initList (compTM F G conv d) lin) (haltList F lmid)
    (start_rel F G conv d lin) rfl hF rfl
  have hS : S'' = @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => []) (Sum.inl F.k₁) lmid := by
    funext k'
    rcases k' with k | k
    · have := congrFun h2 k
      simp only [Embedding.proj, embF, haltList_stk] at this
      by_cases hk : k = F.k₁
      · subst hk
        simp only [Function.update_self] at this ⊢
        rw [← this]; exact (List.map_id' _).symm
      · have h' : (Sum.inl k : CK F G) ≠ Sum.inl F.k₁ := fun e => hk (Sum.inl_injective e)
        rw [Function.update_of_ne h']
        simpa [Function.update_of_ne hk] using this
    · have h' : (Sum.inr k : CK F G) ≠ Sum.inl F.k₁ := Sum.inr_ne_inl
      rw [Function.update_of_ne h', h3 _ (fun k₀ => Sum.inl_ne_inr)]
  refine h1.trans ?_
  rw [hS]
  rfl

omit [Fintype (F.Γ F.k₁)] in
/-- Phase 2: the two transfer loops move F's output onto G's input stack, in order. -/
theorem phase2 (conv : F.Γ F.k₁ → G.Γ G.k₀) (d : F.Γ F.k₁) (lmid : List (F.Γ F.k₁)) :
    (flip bind (TM2.step (compProg F G conv (some d))))^[(lmid.length + 1) + (lmid.length + 1)]
      (some ⟨some (labT F G 0), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => []) (Sum.inl F.k₁) lmid⟩) =
      some ⟨some (labG F G G.main), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => [])
          (Sum.inr (Sum.inl G.k₀)) (lmid.map conv)⟩ := by
  have hne1 : (Sum.inl F.k₁ : CK F G) ≠ Sum.inr (Sum.inr ()) := Sum.inl_ne_inr
  have hne2 : (Sum.inr (Sum.inr ()) : CK F G) ≠ Sum.inr (Sum.inl G.k₀) := by simp
  rw [Function.iterate_add_apply]
  have h1 : (flip bind (TM2.step (compProg F G conv (some d))))^[lmid.length + 1]
      (some ⟨some (labT F G 0), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => []) (Sum.inl F.k₁) lmid⟩) =
      some ⟨some (labT F G 1), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _
          (@Function.update (CK F G) (fun k => List (CΓ F G k)) _
            (@Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => []) (Sum.inl F.k₁) lmid)
            (Sum.inl F.k₁) [])
          (Sum.inr (Sum.inr ())) ((lmid.map id).reverse ++ [])⟩ :=
    transfer_run (Γ := CΓ F G) (Sum.inl F.k₁) (Sum.inr (Sum.inr ())) hne1 id d
      (fun s : Cσ F G => s.2.2) (fun s o => (s.1, s.2.1, o)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (labT F G 0) (labT F G 1) (compProg F G conv (some d)) rfl lmid _ _ (by simp)
  rw [h1]
  have hlen : lmid.length = (List.map id lmid).reverse.length := by simp
  have h2 := transfer_run (Γ := CΓ F G) (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl G.k₀)) hne2 conv
      (conv d) (fun s : Cσ F G => s.2.2) (fun s o => (s.1, s.2.1, o)) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (labT F G 1) (labG F G G.main) (compProg F G conv (some d)) rfl
      (List.reverse (α := CΓ F G (Sum.inr (Sum.inr ()))) lmid) (F.initialState, G.initialState, none)
      (@Function.update (CK F G) (fun k => List (CΓ F G k)) _
          (@Function.update (CK F G) (fun k => List (CΓ F G k)) _
            (@Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => []) (Sum.inl F.k₁) lmid)
            (Sum.inl F.k₁) [])
          (Sum.inr (Sum.inr ())) ((lmid.map id).reverse ++ []))
      (by simp)
  have hlen2 : (List.reverse (α := CΓ F G (Sum.inr (Sum.inr ()))) lmid).length + 1 =
      lmid.length + 1 := by simp
  rw [hlen2] at h2
  refine h2.trans ?_
  congr 2
  funext k
  rcases k with k | k | u
  · simp
  · by_cases hk : k = G.k₀
    · subst hk; simp [List.map_reverse]; exact List.append_nil _
    · simp [hk]
  · simp

omit [Fintype (F.Γ F.k₁)] in
/-- Phase 3: G's run inside the composite ends in the composite's halting configuration. -/
theorem phase3 (conv : F.Γ F.k₁ → G.Γ G.k₀) (d : Option (F.Γ F.k₁)) (lg : List (G.Γ G.k₀))
    (lout : List (G.Γ G.k₁)) (n : ℕ)
    (hG : (flip bind G.step)^[n] (some (initList G lg)) = some (haltList G lout)) :
    (flip bind (TM2.step (compProg F G conv d)))^[n]
      (some ⟨some (labG F G G.main), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => [])
          (Sum.inr (Sum.inl G.k₀)) lg⟩) =
      some ⟨none, (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => [])
          (Sum.inr (Sum.inl G.k₁)) lout⟩ := by
  have hrel : (embG F G).Rel (labG F G) (F.initialState, G.initialState, none) (fun _ => [])
      (initList G lg) ⟨some (labG F G G.main), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => [])
          (Sum.inr (Sum.inl G.k₀)) lg⟩ := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · funext k
      simp only [Embedding.proj, initList_stk]
      by_cases h : k = G.k₀
      · subst h
        simp [embG]
        exact List.map_id' lg
      · simp [embG, Function.update_of_ne h]
    · intro k' hk'
      have h' : k' ≠ Sum.inr (Sum.inl G.k₀) := fun e => hk' G.k₀ (by simp [embG, e])
      exact Function.update_of_ne (β := fun k => List (CΓ F G k)) h' lg (fun _ => [])
  obtain ⟨S'', h1, h2, h3⟩ := (embG F G).run_sim (labG F G) .halt
    G.m (compProg F G conv d) (fun _ => rfl) (F.initialState, G.initialState, none)
    (fun _ => []) n (initList G lg) _ (haltList G lout) hrel rfl hG rfl
  have hS : S'' = @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => [])
      (Sum.inr (Sum.inl G.k₁)) lout := by
    funext k'
    rcases k' with k | k | u
    · have h' : (Sum.inl k : CK F G) ≠ Sum.inr (Sum.inl G.k₁) := Sum.inl_ne_inr
      rw [Function.update_of_ne h', h3 _ (fun k₀ => by simp [embG])]
    · have := congrFun h2 k
      simp only [Embedding.proj, embG, haltList_stk] at this
      by_cases hk : k = G.k₁
      · subst hk
        simp only [Function.update_self] at this ⊢
        rw [← this]; exact (List.map_id' _).symm
      · have h' : (Sum.inr (Sum.inl k) : CK F G) ≠ Sum.inr (Sum.inl G.k₁) := by simpa using hk
        rw [Function.update_of_ne h']
        simpa [Function.update_of_ne hk] using this
    · have h' : (Sum.inr (Sum.inr u) : CK F G) ≠ Sum.inr (Sum.inl G.k₁) := by simp
      rw [Function.update_of_ne h', h3 _ (fun k₀ => by simp [embG])]
  refine h1.trans ?_
  rw [hS]
  rfl

/-- **Step 4, machine level.** If F maps `lin` to `lmid` within `n₁` steps and G maps the
converted `lmid` to `lout` within `n₂` steps, the composite maps `lin` to `lout` within
`n₂ + 2(|lmid| + 1) + n₁` steps. -/
def compTM_outputsInTime (conv : F.Γ F.k₁ → G.Γ G.k₀) (d : F.Γ F.k₁)
    (lin : List (F.Γ F.k₀)) (lmid : List (F.Γ F.k₁)) (lout : List (G.Γ G.k₁)) (n₁ n₂ : ℕ)
    (hF : TM2OutputsInTime F lin (some lmid) n₁)
    (hG : TM2OutputsInTime G (lmid.map conv) (some lout) n₂) :
    TM2OutputsInTime (compTM F G conv (some d)) lin (some lout)
      (n₂ + ((lmid.length + 1) + (lmid.length + 1)) + n₁) := by
  obtain ⟨⟨s₁, e₁⟩, le₁⟩ := hF
  obtain ⟨⟨s₂, e₂⟩, le₂⟩ := hG
  refine ⟨⟨s₂ + ((lmid.length + 1) + (lmid.length + 1)) + s₁, ?_⟩,
    Nat.add_le_add (Nat.add_le_add le₂ le_rfl) le₁⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  have p1 := phase1 F G conv (some d) lin lmid s₁ e₁
  have p2 := phase2 F G conv d lmid
  have p3 := phase3 F G conv (some d) (lmid.map conv) lout s₂ e₂
  refine (congrArg (fun y => (flip bind (TM2.step (compProg F G conv (some d))))^[s₂]
    ((flip bind (TM2.step (compProg F G conv (some d))))^[(lmid.length + 1) + (lmid.length + 1)] y))
    p1).trans ?_
  refine (congrArg (fun y => (flip bind (TM2.step (compProg F G conv (some d))))^[s₂] y) p2).trans ?_
  refine p3.trans ?_
  show some _ = some (haltList (compTM F G conv (some d)) lout)
  congr 1
  have hh := haltList_stk (compTM F G conv (some d)) lout
  cases hc : haltList (compTM F G conv (some d)) lout with
  | mk l v S =>
    rw [hc] at hh
    have hl : l = none := by rw [← show (haltList (compTM F G conv (some d)) lout).l = l by rw [hc]]; rfl
    have hv : v = (F.initialState, G.initialState, none) := by
      rw [← show (haltList (compTM F G conv (some d)) lout).var = v by rw [hc]]; rfl
    subst hl hv
    simp only at hh
    rw [hh]
    rfl

omit [Fintype (F.Γ F.k₁)] in
/-- Phase 2 when the intermediate alphabet is empty: F's output is necessarily empty, and one
step jumps to G's start. -/
theorem phase2_none (conv : F.Γ F.k₁ → G.Γ G.k₀) :
    (flip bind (TM2.step (compProg F G conv none)))^[1]
      (some ⟨some (labT F G 0), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => []) (Sum.inl F.k₁) []⟩) =
      some ⟨some (labG F G G.main), (F.initialState, G.initialState, none),
        @Function.update (CK F G) (fun k => List (CΓ F G k)) _ (fun _ => [])
          (Sum.inr (Sum.inl G.k₀)) []⟩ := by
  show some (TM2.stepAux (compProg F G conv none (labT F G 0)) _ _) = _
  simp only [compProg, labT, TM2.stepAux, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
  rw [Function.update_eq_self_iff.mpr rfl, Function.update_eq_self_iff.mpr rfl]

/-- Step 4 for an empty intermediate alphabet. -/
def compTM_outputsInTime_none (conv : F.Γ F.k₁ → G.Γ G.k₀)
    (lin : List (F.Γ F.k₀)) (lout : List (G.Γ G.k₁)) (n₁ n₂ : ℕ)
    (hF : TM2OutputsInTime F lin (some []) n₁)
    (hG : TM2OutputsInTime G [] (some lout) n₂) :
    TM2OutputsInTime (compTM F G conv none) lin (some lout) (n₂ + 1 + n₁) := by
  obtain ⟨⟨s₁, e₁⟩, le₁⟩ := hF
  obtain ⟨⟨s₂, e₂⟩, le₂⟩ := hG
  refine ⟨⟨s₂ + 1 + s₁, ?_⟩, Nat.add_le_add (Nat.add_le_add le₂ le_rfl) le₁⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  have p1 := phase1 F G conv none lin [] s₁ e₁
  have p2 := phase2_none F G conv
  have p3 := phase3 F G conv none [] lout s₂ e₂
  refine (congrArg (fun y => (flip bind (TM2.step (compProg F G conv none)))^[s₂]
    ((flip bind (TM2.step (compProg F G conv none)))^[1] y)) p1).trans ?_
  refine (congrArg (fun y => (flip bind (TM2.step (compProg F G conv none)))^[s₂] y) p2).trans ?_
  refine p3.trans ?_
  show some _ = some (haltList (compTM F G conv none) lout)
  congr 1
  have hh := haltList_stk (compTM F G conv none) lout
  cases hc : haltList (compTM F G conv none) lout with
  | mk l v S =>
    rw [hc] at hh
    have hl : l = none := by rw [← show (haltList (compTM F G conv none) lout).l = l by rw [hc]]; rfl
    have hv : v = (F.initialState, G.initialState, none) := by
      rw [← show (haltList (compTM F G conv none) lout).var = v by rw [hc]]; rfl
    subst hl hv
    simp only at hh
    rw [hh]
    rfl

end Composite

/-! ### Bounding output length -/

/-- Polynomials with natural-number coefficients are monotone on ℕ. -/
theorem natPoly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

section PushBound

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Largest number of `push` statements on any path through a block. -/
def pushCount : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

/-- Running one block grows any one stack by at most the block's push count. -/
theorem stepAux_length_le (q : TM2.Stmt Γ Λ σ) :
    ∀ (v : σ) (S : ∀ k, List (Γ k)) (k : K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q with
  | push k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _ k).trans ?_
    by_cases hk : k = k'
    · subst hk; simp; omega
    · simp [Function.update_of_ne hk]
  | peek k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, pushCount]
    exact ih _ _ k
  | pop k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _ k).trans ?_
    by_cases hk : k = k'
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  | load a q ih =>
    intro v S k
    simp only [TM2.stepAux, pushCount]
    exact ih _ _ k
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [TM2.stepAux, pushCount]
    cases p v
    · exact (ih₂ v S k).trans (by omega)
    · exact (ih₁ v S k).trans (by omega)
  | goto g =>
    intro v S k
    simp [TM2.stepAux]
  | halt =>
    intro v S k
    simp [TM2.stepAux]

end PushBound

/-- The push constant of a machine: the largest push count over its finitely many blocks. -/
def pushConst (tm : FinTM2) : ℕ :=
  haveI := tm.ΛFin
  Finset.univ.sup fun l => pushCount (tm.m l)

theorem pushCount_le_pushConst (tm : FinTM2) (l : tm.Λ) : pushCount (tm.m l) ≤ pushConst tm := by
  exact @Finset.le_sup _ _ _ _ (@Finset.univ _ tm.ΛFin) (fun l => pushCount (tm.m l)) l
    (@Finset.mem_univ _ tm.ΛFin l)

/-- Over a run of `n` iterations, any stack grows by at most `pushConst tm * n`. -/
theorem run_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (c c₂ : tm.Cfg), (flip bind tm.step)^[n] (some c) = some c₂ →
      (c₂.stk k).length ≤ (c.stk k).length + pushConst tm * n := by
  intro n
  induction n with
  | zero =>
    intro c c₂ h
    simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; simp
  | succ n ih =>
    intro c c₂ h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none =>
      change (flip bind tm.step)^[n] none = some c₂ at h
      rw [Embedding.iterate_none] at h
      cases h
    | some l =>
      change (flip bind tm.step)^[n] (some (TM2.stepAux (tm.m l) v S)) = some c₂ at h
      have h1 := ih _ _ h
      have h2 := stepAux_length_le (tm.m l) v S k
      have h3 := pushCount_le_pushConst tm l
      simp only at h1 ⊢
      rw [Nat.mul_succ]
      omega

/-! ### Polynomial-time composition -/

/-- Weakening the time bound of a `TM2OutputsInTime` proof. -/
def TM2OutputsInTime.mono {tm : FinTM2} {l : List (tm.Γ tm.k₀)} {l' : Option (List (tm.Γ tm.k₁))}
    {m m' : ℕ} (h : TM2OutputsInTime tm l l' m) (hm : m ≤ m') : TM2OutputsInTime tm l l' m' :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hm⟩

/-- **Composition of polynomial-time TM2 functions** (intermediate alphabet nonempty and
finite). -/
noncomputable def TM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g) (b₀ : βΓ) :
    TM2ComputableInPolyTime ea ec (g ∘ f) :=
  haveI : Fintype (hf.tm.Γ hf.tm.k₁) := Fintype.ofEquiv βΓ hf.outputAlphabet.symm
  let conv : hf.tm.Γ hf.tm.k₁ → hg.tm.Γ hg.tm.k₀ := fun x => hg.inputAlphabet.symm (hf.outputAlphabet x)
  let Q : Polynomial ℕ := Polynomial.X + Polynomial.C (pushConst hf.tm) * hf.time
  { tm := compTM hf.tm hg.tm conv (some (hf.outputAlphabet.symm b₀))
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := hg.time.comp Q + 2 * Q + 2 + hf.time
    outputsFun := fun a => by
      have hF := hf.outputsFun a
      have hG := hg.outputsFun (f a)
      have hconv : (List.map hf.outputAlphabet.invFun (eb (f a))).map conv =
          List.map hg.inputAlphabet.invFun (eb (f a)) := by
        simp [conv, List.map_map, Function.comp_def]
      rw [← hconv] at hG
      refine TM2OutputsInTime.mono (compTM_outputsInTime hf.tm hg.tm conv _ _ _ _ _ _ hF hG) ?_
      -- the length of F's output is at most n + pushConst * p_f(n)
      obtain ⟨⟨s₁, e₁⟩, le₁⟩ := hF
      have hlen := run_length_le hf.tm hf.tm.k₁ s₁ _ _ e₁
      have hlen0 : ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk hf.tm.k₁).length
          ≤ (ea a).length := by
        letI := hf.tm.kDecidableEq
        rw [initList_stk]
        by_cases h : hf.tm.k₁ = hf.tm.k₀
        · rw [h]; simp
        · rw [Function.update_of_ne h]; simp
      have hout : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk hf.tm.k₁)
          = List.map hf.outputAlphabet.invFun (eb (f a)) := by
        letI := hf.tm.kDecidableEq
        rw [haltList_stk]; simp
      rw [hout] at hlen
      set n := (ea a).length
      set L := (List.map hf.outputAlphabet.invFun (eb (f a))).length
      have hL : L ≤ Q.eval n := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        have le₁' : s₁ ≤ hf.time.eval n := le₁
        have := Nat.mul_le_mul_left (pushConst hf.tm) le₁'
        omega
      have hLb : (eb (f a)).length = L := by simp [L]
      have hg' := natPoly_eval_mono hg.time hL
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_ofNat]
      rw [hLb]
      omega }

/-- Composition when the intermediate alphabet is empty (every intermediate encoding is `[]`). -/
noncomputable def TM2ComputableInPolyTime.compEmpty {α β γ αΓ βΓ γΓ : Type} [IsEmpty βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) :=
  haveI : IsEmpty (hf.tm.Γ hf.tm.k₁) := hf.outputAlphabet.isEmpty_congr.mpr inferInstance
  haveI : Fintype (hf.tm.Γ hf.tm.k₁) := Fintype.ofIsEmpty
  let conv : hf.tm.Γ hf.tm.k₁ → hg.tm.Γ hg.tm.k₀ := fun x => hg.inputAlphabet.symm (hf.outputAlphabet x)
  { tm := compTM hf.tm hg.tm conv none
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := hg.time + 1 + hf.time
    outputsFun := fun a => by
      have he : ∀ l : List βΓ, l = [] := fun l => by
        cases l with
        | nil => rfl
        | cons x _ => exact isEmptyElim x
      have hF := hf.outputsFun a
      have hG := hg.outputsFun (f a)
      rw [he (eb (f a))] at hF hG
      refine TM2OutputsInTime.mono
        (compTM_outputsInTime_none hf.tm hg.tm conv _ _ _ _ hF hG) ?_
      have := natPoly_eval_mono hg.time (Nat.zero_le (ea a).length)
      simp only [List.length_nil, Polynomial.eval_add, Polynomial.eval_one]
      omega }

/-- **Composition of polynomial-time TM2 functions**, any finite intermediate alphabet. -/
noncomputable def TM2ComputableInPolyTime.comp' {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) :=
  haveI := Classical.propDecidable (Nonempty βΓ)
  if h : Nonempty βΓ then TM2ComputableInPolyTime.comp hf hg (Classical.choice h)
  else
    haveI : IsEmpty βΓ := not_nonempty_iff.mp h
    TM2ComputableInPolyTime.compEmpty hf hg

end Millennium.TM2Composition


/-! ## Consequences for `Problems/PVersusNP/Millennium.lean` -/

namespace Millennium

open Computability

/-- The composition-closure hypothesis of `Millennium.lean`, proved. -/
theorem ClayPVersusNP.Support.polynomialTimeComputableComposition :
    ClayPVersusNP.Support.PolynomialTimeComputableComposition := by
  intro α β γ eα eβ eγ f g hf hg
  haveI := eβ.ΓFin
  exact ⟨TM2Composition.TM2ComputableInPolyTime.comp' hf hg⟩

/-- **`P ⊆ NP`** for the Clay finite-alphabet definitions, with no extra hypothesis. -/
theorem PolynomialTimeContainedInNondeterministicPolynomialTime.unconditional
    (alphabet : Type) [Fintype alphabet] [Nontrivial alphabet] (L : Language (List alphabet))
    (hP : InPolynomialTime (fin_encoding_string alphabet) L) :
    InNondeterministicPolynomialTime (fin_encoding_string alphabet) L :=
  PolynomialTimeContainedInNondeterministicPolynomialTime.of_turing_machine_composition
    ClayPVersusNP.Support.polynomialTimeComputableComposition alphabet L hP

end Millennium
