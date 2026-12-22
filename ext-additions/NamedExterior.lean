import Seven.Named
import Seven.NamedFive

/-!
# A 5-clique outside an 8-clique, at every order

`exterior_five`: let `G` have maximum degree at most 9 and not be 8-colourable, and let `Q` be an
8-clique such that every outside vertex has at most one neighbour in `Q` and no vertex of `Q` has two
adjacent outside neighbours.  Then `G` has a 5-clique disjoint from `Q`.

No minimality is assumed.  Proof: remove `Q`, name its vertices with the eight colours and forbid each
name at the outside neighbours of its vertex.  If the rest had no 5-clique, the named-colours theorem
for graphs with no 5-clique (`named_of_cliqueFree_five`) would colour it, and the names would extend
the colouring to `Q`.

This is the fifth rung of the "clique outside an 8-clique" ladder.  The same argument turns the
named-colours statement for graphs with no `k`-clique into the `k`-th rung.
-/

open Finset

namespace BK9.Reverse.Named

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The induced subgraph on `R` has no `n`-clique if `G` has none inside `R`. -/
theorem free_induce_n {n : ℕ} {R : Finset V} (hK : ∀ K ⊆ R, ¬ G.IsNClique n K) :
    (G.induce (↑R : Set V)).CliqueFree n := by
  intro K hcl
  refine hK (K.map (Function.Embedding.subtype _)) ?_ ?_
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact y.2
  · refine ⟨?_, by rw [card_map]; exact hcl.card_eq⟩
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := mem_map.mp (mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := mem_map.mp (mem_coe.mp hb)
    exact hcl.isClique ha' hb' (fun h => hab (congrArg _ h))

/-- The named-colours theorem for graphs with no 5-clique, on a subset of `V`. -/
theorem five_on {R : Finset V} (hdeg : ∀ v ∈ R, degIn G R v ≤ 9)
    (hK : ∀ K ⊆ R, ¬ G.IsNClique 5 K) {D : Finset V} (hD : D ⊆ R) (c : V → Fin 8)
    (hlow : ∀ v ∈ D, degIn G R v ≤ 8) (hc : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → c u ≠ c v) :
    ∃ φ : V → Fin 8, (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → φ u ≠ φ v) ∧ ∀ v ∈ D, φ v ≠ c v := by
  classical
  obtain ⟨φ', hφ', hav'⟩ := NamedBrooks.named_of_cliqueFree_five (G := G.induce (↑R : Set V))
    (fun v => by rw [degree_induce_eq_degIn]; exact hdeg v.1 v.2) (free_induce_n hK)
    (univ.filter fun v : (↑R : Set V) => v.1 ∈ D) (fun v => c v.1)
    (fun v hv => by rw [degree_induce_eq_degIn]; exact hlow v.1 (mem_filter.mp hv).2)
    (fun u hu v hv huv => hc u.1 (mem_filter.mp hu).2 v.1 (mem_filter.mp hv).2 huv)
  obtain ⟨φ, h4, h5⟩ := on_of_induce (G := G) (D := D) (c := c) φ' (fun u v huv => hφ' u v huv)
    (fun v hv => hav' v (mem_filter.mpr ⟨mem_univ _, hv⟩))
  exact ⟨φ, h4, fun v hv => h5 v hv (hD hv)⟩

/-- **A 5-clique outside an 8-clique.**  No minimality is assumed. -/
theorem exterior_five (hdeg : ∀ v, G.degree v ≤ 9) (hbad : ¬ G.Colorable 8) {Q : Finset V}
    (hQ : G.IsNClique 8 Q) (hone : ∀ x, x ∉ Q → (Q.filter fun q => G.Adj x q).card ≤ 1)
    (hind : ∀ q ∈ Q, ∀ x, x ∉ Q → ∀ y, y ∉ Q → G.Adj q x → G.Adj q y → ¬ G.Adj x y) :
    ∃ S : Finset V, G.IsNClique 5 S ∧ Disjoint S Q := by
  by_contra hno
  apply hbad
  obtain ⟨D, c, name, hDR, hlow, hcon, hDq, hinj⟩ := contact_data hdeg hQ hone
  obtain ⟨φ, hφ, hav⟩ := five_on (G := G) (R := univ \ Q)
    (fun v _ => (degIn_le_degree (univ \ Q) v).trans (hdeg v))
    (fun K hKR hK5 => hno ⟨K, hK5,
      disjoint_left.mpr (fun x hxK hxQ => (mem_sdiff.mp (hKR hxK)).2 hxQ)⟩)
    hDR c hlow
    (by
      intro u hu v hv huv heq
      obtain ⟨huQ, qu, hqu, huq⟩ := hDq u hu
      obtain ⟨hvQ, qv, hqv, hvq⟩ := hDq v hv
      have e1 := (hcon u huQ qu hqu huq).2
      have e2 := (hcon v hvQ qv hqv hvq).2
      have e3 : qu = qv := hinj qu hqu qv hqv (by rw [← e1, ← e2]; exact heq)
      rw [← e3] at hvq
      exact hind qu hqu u huQ v hvQ huq.symm hvq.symm huv)
  exact extend_eight name hinj φ hφ (fun x hx q hq hxq => by
    have h := hcon x hx q hq hxq
    rw [← h.2]
    exact hav x h.1)

/-- For a counterexample with the fewest vertices the first hypothesis holds by itself. -/
theorem exterior_five_minimum (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q)
    (hind : ∀ q ∈ Q, ∀ x, x ∉ Q → ∀ y, y ∉ Q → G.Adj q x → G.Adj q y → ¬ G.Adj x y) :
    ∃ S : Finset V, G.IsNClique 5 S ∧ Disjoint S Q :=
  exterior_five g.degree_le g.not_colorable hQ (fun x hx => Eight.le_one_of_eight g hQ hx) hind

end BK9.Reverse.Named
