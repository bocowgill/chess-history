module

public import ChessPerfectPlay.Chess5154.SaveDraw

@[expose] public section

/-!
# Picking a common optimal action for a class of histories

The order of priority is winning, then claiming, then playing to
avoid defeat. A single winning move shared by the winning members
is also safe at the drawn members.
-/

namespace Chess.History

variable {α : Type}

structure Sufficient (read : Game → α) : Prop where
  window : ∀ g h, read g = read h → SameView 96 g h
  claims : ∀ g h, Sequence g → Sequence h → read g = read h → (CanClaimDraw g ↔ CanClaimDraw h)

variable {read : Game → α}

theorem Sufficient.common (ok : Sufficient read) (x : α) :
    ∃ a, ∀ g, Reachable g → Live g → read g = x → Best g a := by
  classical
  by_cases win : ∃ g, Opportunity g ∧ read g = x
  · obtain ⟨g,hg,rfl⟩ := win
    obtain ⟨m,spec⟩ := common96 g hg
    have good := spec g hg (.refl ..)
    refine ⟨.play m,?_⟩
    intro h rh lh eq
    have v := ok.window _ _ eq.symm
    exact ⟨⟨lh,v.1 ▸ good.1⟩,fun wh ↦ ⟨m,rfl,spec h ⟨rh,lh,wh⟩ v⟩,
      fun _ ↦ secure_transfer v hg.1.sequence rh.sequence good.1 (good.secure hg.1 hg.2.1)⟩
  have no (g : Game) (rg : Reachable g) (lg : Live g) (eq : read g = x) :
      ¬WinsFrom g.current.turn g := fun yes ↦ win ⟨g,⟨rg,lg,yes⟩,eq⟩
  by_cases draw : ∃ g, Reachable g ∧ Live g ∧ read g = x ∧ ¬WinsFrom g.current.turn.other g
  · obtain ⟨g,rg,lg,eg,save⟩ := draw
    by_cases claim : CanClaimDraw g
    · refine ⟨.claimDraw,?_⟩
      intro h rh lh eh
      exact ⟨⟨lh,(ok.claims _ _ rg.sequence rh.sequence (eg.trans eh.symm)).mp claim⟩,
        fun yes ↦ (no h rh lh eh yes).elim,fun _ ↦ trivial⟩
    obtain ⟨m,leg,secure⟩ := secure_play rg lg save claim
    refine ⟨.play m,?_⟩
    intro h rh lh eh
    have v := ok.window _ _ (eg.trans eh.symm)
    exact ⟨⟨lh,v.1 ▸ leg⟩,fun yes ↦ (no h rh lh eh yes).elim,
      fun _ ↦ secure_transfer v rg.sequence rh.sequence leg secure⟩
  by_cases active : ∃ g, Reachable g ∧ Live g ∧ read g = x
  · obtain ⟨g,_,lg,eg⟩ := active
    obtain ⟨m,leg⟩ := lg.hasMove
    refine ⟨.play m,?_⟩
    intro h rh lh eh
    have v := ok.window _ _ (eg.trans eh.symm)
    exact ⟨⟨lh,v.1 ▸ leg⟩,fun yes ↦ (no h rh lh eh yes).elim,
      fun safe ↦ (draw ⟨h,rh,lh,eh,safe⟩).elim⟩
  exact ⟨.claimDraw,fun h rh lh eh ↦ (active ⟨h,rh,lh,eh⟩).elim⟩

theorem Sufficient.policy (ok : Sufficient read) :
    ∃ s, (∀ g h, read g = read h → s g = s h) ∧ OptimalPolicy s := by
  choose move hm using ok.common
  exact ⟨move ∘ read,fun _ _ e ↦ congrArg move e,
    optimal_of_best fun g rg lg ↦ hm _ g rg lg rfl⟩

def recent (n : ℕ) (g : Game) := (g.current,g.previous.take n)
def informed (n : ℕ) (g : Game) := (recent n g,CanClaimDraw g)

def UsesClaimWindow (n : ℕ) (s : Strategy) : Prop :=
  ∀ g h, SameView n g h → (CanClaimDraw g ↔ CanClaimDraw h) → s g = s h

theorem recent_eq (n : ℕ) (g h : Game) : recent n g = recent n h ↔ SameView n g h :=
  Prod.mk.injEq .. ▸ Iff.rfl

theorem enough_plain : ∃ s, UsesWindow 98 s ∧ OptimalPolicy s := by
  have ok : Sufficient (recent 98) := by
    refine ⟨fun g h eq ↦ ((recent_eq _ _ _).mp eq).mono (by decide),?_⟩
    exact fun g h sg sh eq ↦ same_claim ((recent_eq _ _ _).mp eq) sg sh
  obtain ⟨s,uses,optimal⟩ := ok.policy
  exact ⟨s,fun _ _ v ↦ uses _ _ ((recent_eq _ _ _).mpr v),optimal⟩

theorem enough_informed : ∃ s, UsesClaimWindow 96 s ∧ OptimalPolicy s := by
  have ok : Sufficient (informed 96) := by
    refine ⟨fun g h eq ↦ (recent_eq _ _ _).mp (congrArg Prod.fst eq),?_⟩
    exact fun g h _ _ eq ↦ iff_of_eq (congrArg Prod.snd eq)
  obtain ⟨s,uses,optimal⟩ := ok.policy
  exact ⟨s,fun g h v q ↦ uses _ _ (congrArg₂ Prod.mk
    ((recent_eq _ _ _).mpr v) (propext q)),optimal⟩

theorem optimal_informed (k : ℕ) : (∃ s, UsesClaimWindow k s ∧ OptimalPolicy s) ↔ 96 ≤ k := by
  constructor
  · rintro ⟨s,uses,policy⟩
    exact memory_lower (n := k) policy.1 fun g h _ _ _ _ v _ q ↦ uses g h v q
  intro le
  obtain ⟨s,uses,policy⟩ := enough_informed
  exact ⟨s,fun g h v ↦ uses g h (v.mono le),policy⟩

end Chess.History
