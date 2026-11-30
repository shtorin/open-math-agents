import OMAReductions.R_mo_75585_R1

-- Step mo-75585.R1.H1: hypothesis H1 of reduction mo-75585.R1
-- Credit: @shtorin

namespace MO75585H1

lemma mem_gen_powersetCard (T : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (S : Finset ℕ) :
    S ∈ OMA.S_mo_75585.gen (T.powersetCard k) ↔ S ⊆ T ∧ k ≤ S.card := by
  unfold OMA.S_mo_75585.gen
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨G, ⟨hG, hne⟩, rfl⟩
    refine ⟨Finset.sup_le fun A hA => (Finset.mem_powersetCard.mp (hG hA)).1, ?_⟩
    obtain ⟨A, hA⟩ := hne
    have hAk := (Finset.mem_powersetCard.mp (hG hA)).2
    rw [← hAk]
    exact Finset.card_le_card (Finset.le_sup (f := id) hA)
  · rintro ⟨hST, hkS⟩
    refine ⟨S.powersetCard k, ⟨Finset.powersetCard_mono hST, ?_⟩, ?_⟩
    · exact Finset.powersetCard_nonempty.mpr hkS
    · apply le_antisymm
      · exact Finset.sup_le fun A hA => (Finset.mem_powersetCard.mp hA).1
      · intro x hx
        obtain ⟨A, hxA, hAS, hAc⟩ := Finset.exists_subsuperset_card_eq
          (Finset.singleton_subset_iff.mpr hx) (by simpa using hk) hkS
        exact Finset.mem_sup.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨hAS, hAc⟩,
          hxA (Finset.mem_singleton_self x)⟩

lemma card_gen_powersetCard (T : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (OMA.S_mo_75585.gen (T.powersetCard k)).card =
      ∑ j ∈ Finset.Icc k T.card, T.card.choose j := by
  have h : OMA.S_mo_75585.gen (T.powersetCard k) =
      (Finset.Icc k T.card).biUnion (fun j => T.powersetCard j) := by
    ext S
    rw [mem_gen_powersetCard T hk, Finset.mem_biUnion]
    constructor
    · rintro ⟨hST, hkS⟩
      exact ⟨S.card, Finset.mem_Icc.mpr ⟨hkS, Finset.card_le_card hST⟩,
        Finset.mem_powersetCard.mpr ⟨hST, rfl⟩⟩
    · rintro ⟨j, hj, hS⟩
      obtain ⟨hST, rfl⟩ := Finset.mem_powersetCard.mp hS
      exact ⟨hST, (Finset.mem_Icc.mp hj).1⟩
  rw [h, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ => Finset.card_powersetCard j T
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hi hj =>
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

theorem solution : ∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ F : Finset (Finset ℕ),
    F.card = n.choose k → (∀ A ∈ F, A.card = k) → (F.sup id).card ≤ n →
    (∑ j ∈ Finset.Icc k n, n.choose j ≤ (OMA.S_mo_75585.gen F).card) ∧
    ((OMA.S_mo_75585.gen F).card = ∑ j ∈ Finset.Icc k n, n.choose j ↔
      ∃ T : Finset ℕ, T.card = n ∧ F = Finset.powersetCard k T) := by
  intro n k hk _ F hF hA hU
  obtain ⟨T, hUT, -, hTn⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₂ := Finset.range n)) hU (by
      simpa using Finset.card_le_card (Finset.subset_union_right (s₁ := F.sup id)
        (s₂ := Finset.range n)))
  have hsub : F ⊆ T.powersetCard k := fun A hAF =>
    Finset.mem_powersetCard.mpr ⟨(Finset.le_sup (f := id) hAF).trans hUT, hA A hAF⟩
  have hFT : F = T.powersetCard k :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_powersetCard, hTn, hF])
  have hcard : (OMA.S_mo_75585.gen F).card = ∑ j ∈ Finset.Icc k n, n.choose j := by
    rw [hFT, card_gen_powersetCard T hk, hTn]
  exact ⟨hcard.ge, iff_of_true hcard ⟨T, hTn, hFT⟩⟩

end MO75585H1

theorem OMA.solution : OMA.R_mo_75585_R1.H1 := MO75585H1.solution
