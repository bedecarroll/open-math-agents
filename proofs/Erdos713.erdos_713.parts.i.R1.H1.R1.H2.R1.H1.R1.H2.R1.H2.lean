import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Füredi's graphs. Let K be a finite field and H a subgroup of its unit group.
H acts on the nonzero pairs by scaling. Two distinct orbits are adjacent when
a*x+b*y lies in H for representatives (a,b), (x,y); this does not depend on the
representatives. Every orbit has |H| elements. Every vertex has at least
|K|-1 neighbours (the line a*x+b*y=1 meets |K| orbits), and two distinct
vertices have at most |H| common neighbours (solve a 2 by 2 linear system for
each element of H; proportional representatives have no common neighbour).
With K the integers modulo a prime q and H the roots of unity of order t-1
this gives the graphs of Füredi, New asymptotics for bipartite Turán numbers,
JCTA 75 (1996).
-/

open SimpleGraph Finset
open scoped Classical

namespace E713FurediGraph

variable {K : Type} [Field K] [Fintype K] (H : Subgroup Kˣ)

/-- Scaling orbits of nonzero pairs. -/
def orb : Setoid {v : K × K // v ≠ 0} where
  r v w := ∃ h ∈ H, w.1 = ((h : K)*v.1.1,(h : K)*v.1.2)
  iseqv := by
    refine ⟨fun v => ⟨1,H.one_mem,by simp⟩,?_,?_⟩
    · rintro v w ⟨h,hh,e⟩
      refine ⟨h⁻¹,H.inv_mem hh,?_⟩
      rw [e]
      simp
    · rintro u v w ⟨h,hh,e⟩ ⟨k,hk,f⟩
      refine ⟨k*h,H.mul_mem hk hh,?_⟩
      rw [f,e]
      simp [mul_assoc]

/-- The graph on orbits. -/
def graph : SimpleGraph (Quotient (orb H)) where
  Adj A C := A ≠ C ∧ ∃ v w, Quotient.mk (orb H) v = A ∧ Quotient.mk (orb H) w = C ∧
    ∃ h ∈ H, v.1.1*w.1.1+v.1.2*w.1.2 = (h : K)
  symm := ⟨by
    rintro A C ⟨ne,v,w,rfl,rfl,h,hh,e⟩
    exact ⟨ne.symm,w,v,rfl,rfl,h,hh,by rw [← e]; ring⟩⟩
  loopless := ⟨fun A h => h.1 rfl⟩

omit [Fintype K] in
theorem adj_rep (v w : {v : K × K // v ≠ 0})
    (adj : (graph H).Adj (Quotient.mk (orb H) v) (Quotient.mk (orb H) w)) :
    ∃ h ∈ H, v.1.1*w.1.1+v.1.2*w.1.2 = (h : K) := by
  obtain ⟨_,v',w',ev,ew,h,hh,e⟩ := adj
  obtain ⟨a,ha,fa⟩ := Quotient.exact ev
  obtain ⟨b,hb,fb⟩ := Quotient.exact ew
  refine ⟨a*b*h,H.mul_mem (H.mul_mem ha hb) hh,?_⟩
  rw [fa,fb]
  push_cast
  rw [← e]
  ring

omit [Fintype K] in
theorem adj_unit (v : {v : K × K // v ≠ 0}) (C : Quotient (orb H))
    (adj : (graph H).Adj (Quotient.mk (orb H) v) C) :
    ∃ w : {v : K × K // v ≠ 0}, Quotient.mk (orb H) w = C ∧ v.1.1*w.1.1+v.1.2*w.1.2 = 1 := by
  obtain ⟨w,rfl⟩ := Quotient.exists_rep C
  obtain ⟨h,hh,e⟩ := adj_rep H v w adj
  have nz : (((h⁻¹ : Kˣ) : K)*w.1.1,((h⁻¹ : Kˣ) : K)*w.1.2) ≠ (0 : K × K) := by
    intro z
    apply w.2
    have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    simp only [Prod.fst_zero,Prod.snd_zero,mul_eq_zero,Units.ne_zero,false_or] at z1 z2
    exact Prod.ext z1 z2
  refine ⟨⟨_,nz⟩,Quotient.sound ⟨h,hh,?_⟩,?_⟩
  · simp
  · change v.1.1*(((h⁻¹ : Kˣ) : K)*w.1.1)+v.1.2*(((h⁻¹ : Kˣ) : K)*w.1.2) = 1
    calc _ = ((h⁻¹ : Kˣ) : K)*(v.1.1*w.1.1+v.1.2*w.1.2) := by ring
         _ = 1 := by rw [e]; simp

/-- Two distinct vertices have at most |H| common neighbours. -/
theorem common (A A' : Quotient (orb H)) (ne : A ≠ A') :
    ((graph H).neighborFinset A ∩ (graph H).neighborFinset A').card ≤ Nat.card H := by
  rw [Nat.card_eq_fintype_card]
  obtain ⟨v,rfl⟩ := Quotient.exists_rep A
  obtain ⟨v',rfl⟩ := Quotient.exists_rep A'
  obtain ⟨⟨⟨a,b⟩,vz⟩,rfl⟩ : ∃ x, x = v := ⟨v,rfl⟩
  obtain ⟨⟨⟨a',b'⟩,vz'⟩,rfl⟩ : ∃ x, x = v' := ⟨v',rfl⟩
  let D : K := a*b'-b*a'
  have facts (C) (hC : C ∈ (graph H).neighborFinset (Quotient.mk (orb H) ⟨(a,b),vz⟩) ∩
      (graph H).neighborFinset (Quotient.mk (orb H) ⟨(a',b'),vz'⟩)) :
      ∃ (w : {v : K × K // v ≠ 0}) (h : H), Quotient.mk (orb H) w = C ∧ a*w.1.1+b*w.1.2 = 1 ∧
        a'*w.1.1+b'*w.1.2 = ((h : Kˣ) : K) := by
    obtain ⟨h1,h2⟩ := mem_inter.mp hC
    obtain ⟨w,rfl,e⟩ := adj_unit H _ C (((graph H).mem_neighborFinset _ _).mp h1)
    obtain ⟨h,hh,f⟩ := adj_rep H _ w (((graph H).mem_neighborFinset _ _).mp h2)
    exact ⟨w,⟨h,hh⟩,rfl,e,f⟩
  by_cases dz : D = 0
  · have empty : (graph H).neighborFinset (Quotient.mk (orb H) ⟨(a,b),vz⟩) ∩
        (graph H).neighborFinset (Quotient.mk (orb H) ⟨(a',b'),vz'⟩) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro C hC
      obtain ⟨w,h,-,e,f⟩ := facts C hC
      apply ne
      apply Quotient.sound
      refine ⟨h,h.2,?_⟩
      have dz' : a*b' = b*a' := sub_eq_zero.mp dz
      change (a',b') = (((h : Kˣ) : K)*a,((h : Kˣ) : K)*b)
      rw [← f]
      refine Prod.ext ?_ ?_
      · change a' = (a'*w.1.1+b'*w.1.2)*a
        linear_combination -a'*e-w.1.2*dz'
      · change b' = (a'*w.1.1+b'*w.1.2)*b
        linear_combination -b'*e+w.1.1*dz'
    rw [empty]
    simp
  · let g (h : H) : Quotient (orb H) :=
      if hz : ((b'-b*((h : Kˣ) : K))/D,(a*((h : Kˣ) : K)-a')/D) = (0 : K × K)
      then Quotient.mk (orb H) ⟨(a,b),vz⟩ else Quotient.mk (orb H) ⟨_,hz⟩
    have sub : (graph H).neighborFinset (Quotient.mk (orb H) ⟨(a,b),vz⟩) ∩
        (graph H).neighborFinset (Quotient.mk (orb H) ⟨(a',b'),vz'⟩) ⊆ univ.image g := by
      intro C hC
      obtain ⟨w,h,rfl,e,f⟩ := facts C hC
      apply mem_image.mpr
      refine ⟨h,mem_univ _,?_⟩
      have x1 : (b'-b*((h : Kˣ) : K))/D = w.1.1 := by
        rw [div_eq_iff dz,← f]
        change _ = w.1.1*(a*b'-b*a')
        linear_combination -b'*e
      have x2 : (a*((h : Kˣ) : K)-a')/D = w.1.2 := by
        rw [div_eq_iff dz,← f]
        change _ = w.1.2*(a*b'-b*a')
        linear_combination a'*e
      have eq : ((b'-b*((h : Kˣ) : K))/D,(a*((h : Kˣ) : K)-a')/D) = w.1 := Prod.ext x1 x2
      have hz : ¬ ((b'-b*((h : Kˣ) : K))/D,(a*((h : Kˣ) : K)-a')/D) = (0 : K × K) := by
        rw [eq]
        exact w.2
      simp only [g,dif_neg hz]
      congr 1
      exact Subtype.ext eq
    exact (card_le_card sub).trans (card_image_le.trans (by simp))

/-- Every vertex has at least |K|-1 neighbours. -/
theorem degree (A : Quotient (orb H)) : Fintype.card K-1 ≤ (graph H).degree A := by
  obtain ⟨v,rfl⟩ := Quotient.exists_rep A
  obtain ⟨⟨⟨a,b⟩,vz⟩,rfl⟩ : ∃ x, x = v := ⟨v,rfl⟩
  have point : ∃ c d : K, a*c+b*d = 1 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => vz (by rw [ha,hb]; rfl)
      exact ⟨0,b⁻¹,by simp [hb]⟩
    · exact ⟨a⁻¹,0,by simp [ha]⟩
  obtain ⟨c,d,cd⟩ := point
  have line (s : K) : a*(c-s*b)+b*(d+s*a) = 1 := by linear_combination cd
  have nz (s : K) : (c-s*b,d+s*a) ≠ (0 : K × K) := by
    intro z
    have l := line s
    have z1 : c-s*b = 0 := congrArg Prod.fst z
    have z2 : d+s*a = 0 := congrArg Prod.snd z
    rw [z1,z2] at l
    simp at l
  let f (s : K) : Quotient (orb H) := Quotient.mk (orb H) ⟨_,nz s⟩
  have inj : Function.Injective f := by
    intro s s' e
    obtain ⟨h,_,eq⟩ := Quotient.exact e
    have e1 : c-s'*b = (h : K)*(c-s*b) := (Prod.ext_iff.mp eq).1
    have e2 : d+s'*a = (h : K)*(d+s*a) := (Prod.ext_iff.mp eq).2
    have one : (h : K) = 1 := by
      have l := line s
      have l' := line s'
      rw [e1,e2] at l'
      linear_combination l'-(h : K)*l
    rw [one,one_mul] at e1 e2
    have za : (s-s')*a = 0 := by linear_combination -e2
    have zb : (s-s')*b = 0 := by linear_combination e1
    by_contra diff
    have nzs : s-s' ≠ 0 := sub_ne_zero.mpr diff
    apply vz
    exact Prod.ext ((mul_eq_zero.mp za).resolve_left nzs) ((mul_eq_zero.mp zb).resolve_left nzs)
  have sub : (univ.image f).erase (Quotient.mk (orb H) ⟨(a,b),vz⟩) ⊆
      (graph H).neighborFinset (Quotient.mk (orb H) ⟨(a,b),vz⟩) := by
    intro C hC
    obtain ⟨ne,im⟩ := mem_erase.mp hC
    obtain ⟨s,_,rfl⟩ := mem_image.mp im
    apply ((graph H).mem_neighborFinset _ _).mpr
    exact ⟨ne.symm,_,_,rfl,rfl,1,H.one_mem,by simpa using line s⟩
  have h := card_le_card sub
  rw [(graph H).card_neighborFinset_eq_degree] at h
  have size : (univ.image f).card = Fintype.card K := by rw [card_image_of_injective _ inj,card_univ]
  have er := pred_card_le_card_erase (s:=univ.image f) (a:=Quotient.mk (orb H) ⟨(a,b),vz⟩)
  omega

/-- Every orbit has |H| elements. -/
theorem fiber (A : Quotient (orb H)) :
    Fintype.card {v : {v : K × K // v ≠ 0} // Quotient.mk (orb H) v = A} = Nat.card H := by
  rw [Nat.card_eq_fintype_card]
  obtain ⟨v,rfl⟩ := Quotient.exists_rep A
  have nz (h : H) : (((h : Kˣ) : K)*v.1.1,((h : Kˣ) : K)*v.1.2) ≠ (0 : K × K) := by
    intro z
    apply v.2
    have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    simp only [Prod.fst_zero,Prod.snd_zero,mul_eq_zero,Units.ne_zero,false_or] at z1 z2
    exact Prod.ext z1 z2
  let f (h : H) : {w : {v : K × K // v ≠ 0} // Quotient.mk (orb H) w = Quotient.mk (orb H) v} :=
    ⟨⟨_,nz h⟩,(Quotient.sound ⟨h,h.2,rfl⟩ : Quotient.mk (orb H) v = Quotient.mk (orb H) ⟨_,nz h⟩).symm⟩
  symm
  apply Fintype.card_of_bijective (f:=f)
  constructor
  · intro h k e
    have eq : (((h : Kˣ) : K)*v.1.1,((h : Kˣ) : K)*v.1.2) = (((k : Kˣ) : K)*v.1.1,((k : Kˣ) : K)*v.1.2) :=
      congrArg (fun x => x.1.1) e
    have e1 := (Prod.ext_iff.mp eq).1
    have e2 := (Prod.ext_iff.mp eq).2
    simp only at e1 e2
    apply Subtype.ext
    apply Units.ext
    by_cases z1 : v.1.1 = 0
    · have z2 : v.1.2 ≠ 0 := fun z2 => v.2 (Prod.ext z1 z2)
      exact mul_right_cancel₀ z2 e2
    · exact mul_right_cancel₀ z1 e1
  · rintro ⟨w,hw⟩
    obtain ⟨h,hh,e⟩ := Quotient.exact hw.symm
    exact ⟨⟨h,hh⟩,Subtype.ext (Subtype.ext e.symm)⟩

theorem vertices : Fintype.card (Quotient (orb H))*Nat.card H+1 = (Fintype.card K)^2 := by
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (orb H)))
  rw [Fintype.card_sigma] at total
  simp only [fiber H] at total
  rw [sum_const,card_univ,smul_eq_mul] at total
  have nonzero : Fintype.card {v : K × K // v ≠ 0}+1 = Fintype.card (K × K) := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.mpr (show Nonempty (K × K) from ⟨0⟩)
    omega
  rw [total,nonzero,Fintype.card_prod,pow_two]

theorem edges : Fintype.card (Quotient (orb H))*(Fintype.card K-1) ≤ 2*(graph H).edgeFinset.card := by
  have h := sum_le_sum (s:=univ) fun A _ => degree H A
  rw [sum_const,card_univ,smul_eq_mul,(graph H).sum_degrees_eq_twice_card_edges] at h
  exact h

theorem free_of_common {W : Type} [Fintype W] (X : SimpleGraph W) (t : ℕ)
    (few : ∀ A A', A ≠ A' → (X.neighborFinset A ∩ X.neighborFinset A').card < t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free X := by
  rintro ⟨e⟩
  have edge (i : Fin 2) (j : Fin t) : X.Adj (e (Sum.inl i)) (e (Sum.inr j)) :=
    e.toHom.map_rel' (show (completeBipartiteGraph (Fin 2) (Fin t)).Adj (Sum.inl i) (Sum.inr j) from Or.inl ⟨rfl,rfl⟩)
  have ne : e (Sum.inl 0) ≠ e (Sum.inl 1) := fun h => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (e.injective h))
  have sub : (univ : Finset (Fin t)).image (fun j => e (Sum.inr j)) ⊆
      X.neighborFinset (e (Sum.inl 0)) ∩ X.neighborFinset (e (Sum.inl 1)) := by
    intro C hC
    obtain ⟨j,_,rfl⟩ := mem_image.mp hC
    exact mem_inter.mpr ⟨(X.mem_neighborFinset _ _).mpr (edge 0 j),(X.mem_neighborFinset _ _).mpr (edge 1 j)⟩
  have size : ((univ : Finset (Fin t)).image (fun j => e (Sum.inr j))).card = t := by
    rw [card_image_of_injective (f:=fun j : Fin t => e (Sum.inr j)) _ (fun i j h => Sum.inr.inj (e.injective h)),card_univ,Fintype.card_fin]
  have h := (card_le_card sub).trans_lt (few _ _ ne)
  omega

theorem package : ∃ (W : Type) (_ : Fintype W) (X : SimpleGraph W),
    Fintype.card W*Nat.card H+1 = (Fintype.card K)^2 ∧
    (∀ t, Nat.card H < t → (completeBipartiteGraph (Fin 2) (Fin t)).Free X) ∧
    Fintype.card W*(Fintype.card K-1) ≤ 2*X.edgeFinset.card := by
  refine ⟨_,inferInstance,graph H,vertices H,?_,?_⟩
  · intro t ht
    apply free_of_common
    intro A A' ne
    have h := (common H A A' ne).trans_lt ht
    convert! h using 1
    congr!
  · have h := edges H
    convert! h using 1

end E713FurediGraph

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro t q ht prime dvd
  let : Fact q.Prime := ⟨prime⟩
  have : NeZero (q-1) := ⟨by have := prime.two_le; omega⟩
  have : NeZero (t-1) := ⟨by omega⟩
  have enough : HasEnoughRootsOfUnity (ZMod q) (t-1) := HasEnoughRootsOfUnity.of_dvd (ZMod q) dvd
  obtain ⟨ζ,prim⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (ZMod q) (t-1)
  have size : Nat.card (rootsOfUnity (t-1) (ZMod q)) = t-1 := prim.card_rootsOfUnity
  obtain ⟨W,inst,X,verts,free,edge⟩ := E713FurediGraph.package (rootsOfUnity (t-1) (ZMod q))
  rw [size,ZMod.card] at verts
  rw [ZMod.card] at edge
  refine ⟨W,inst,X,?_,free t (by omega),edge⟩
  rw [mul_comm]
  omega
