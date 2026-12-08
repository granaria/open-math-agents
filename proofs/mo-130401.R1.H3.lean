import OMAReductions.R_mo_130401_R1

-- Step mo-130401.R1.H3: hypothesis H3 of reduction mo-130401.R1
-- Credit: @granaria


namespace OMA.Sol_mo_130401_R1_H3

open Function Set Cardinal
open scoped TensorProduct

section RingHelpers

private theorem extend_ringEquiv
    {R S L T : Type} [Field R] [Field S] [Field L] [Field T]
    [Algebra R L] [Algebra S T] [IsAlgClosed L] [IsAlgClosed T]
    (e : R ≃+* S) (h : Algebra.trdeg R L = Algebra.trdeg S T) :
    ∃ g : L ≃+* T, ∀ r, g (algebraMap R L r) = algebraMap S T (e r) := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' R L
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' S T
  let i : ι ≃ κ := (Cardinal.eq.mp
    (hx.cardinalMk_eq_trdeg.trans (h.trans hy.cardinalMk_eq_trdeg.symm))).some
  let z := y ∘ i
  have hz : IsTranscendenceBasis S z := hy.comp_equiv i
  let X := IntermediateField.adjoin R (range x)
  let Z := IntermediateField.adjoin S (range z)
  let q : FractionRing (MvPolynomial ι R) ≃+* FractionRing (MvPolynomial ι S) :=
    IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv ι e)
  let p : X ≃+* Z :=
    hx.1.aevalEquivField.toRingEquiv.symm.trans (q.trans hz.1.aevalEquivField.toRingEquiv)
  have p_base (r : R) : p (algebraMap R X r) = algebraMap S Z (e r) := by
    let a := algebraMap R (FractionRing (MvPolynomial ι R)) r
    have ha := hx.1.aevalEquivField.commutes r
    change hx.1.aevalEquivField a = _ at ha
    rw [← ha]
    simp only [p, RingEquiv.trans_apply]
    have cancel := hx.1.aevalEquivField.toRingEquiv.symm_apply_apply a
    rw [show hx.1.aevalEquivField.toRingEquiv.symm (hx.1.aevalEquivField a) = a from cancel]
    have hq : q a = algebraMap S (FractionRing (MvPolynomial ι S)) (e r) := by
      change q (algebraMap (MvPolynomial ι R) _ (MvPolynomial.C r)) = _
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.C_eq_algebraMap,
        IsScalarTower.algebraMap_apply S (MvPolynomial ι S) (FractionRing (MvPolynomial ι S))]
      rfl
    change hz.1.aevalEquivField (q a) = _
    rw [hq, AlgEquiv.commutes]
  have : Module.IsTorsionFree X L := .of_smul_eq_zero fun r a h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr => (algebraMap X L).injective (by simpa using hr)) id
  have : Module.IsTorsionFree Z T := .of_smul_eq_zero fun r a h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr => (algebraMap Z T).injective (by simpa using hr)) id
  have : IsAlgClosure X L := ⟨inferInstance, hx.isAlgebraic_field⟩
  have : IsAlgClosure Z T := ⟨inferInstance, hz.isAlgebraic_field⟩
  refine ⟨IsAlgClosure.equivOfEquiv L T p, fun r => ?_⟩
  change IsAlgClosure.equivOfEquiv L T p (algebraMap X L (algebraMap R X r)) =
    algebraMap Z T (algebraMap S Z (e r))
  rw [IsAlgClosure.equivOfEquiv_algebraMap, p_base]

private theorem isAlgebraic_map_of_commutes
    {R S K : Type} [Field R] [Field S] [Field K] [Algebra R K] [Algebra S K]
    (e : R ≃+* S) (s : K ≃+* K)
    (commute : ∀ y, s (algebraMap R K y) = algebraMap S K (e y))
    {x : K} (hx : IsAlgebraic R x) : IsAlgebraic S (s x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hcomp : (algebraMap S K).comp e.toRingHom =
      s.toRingHom.comp (algebraMap R K) := RingHom.ext fun y => (commute y).symm
  refine ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  change p.eval₂ (s.toRingHom.comp (algebraMap R K)) (s.toRingHom x) = 0
  rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpx, map_zero]

private theorem specialize {k C : Type} [Field k] [IsAlgClosed k] [CommRing C]
    [Nontrivial C] [Algebra k C] [Algebra.FiniteType k C] : Nonempty (C →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C
  let := Ideal.Quotient.field m
  let := finite_of_finite_type_of_isJacobsonRing k (C ⧸ m)
  exact ⟨(IsAlgClosed.lift : (C ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

private theorem tensor_domain {k A B : Type} [Field k] [IsAlgClosed k]
    [Field A] [Field B] [Algebra k A] [Algebra k B] :
    IsDomain (A ⊗[k] B) := by
  classical
  let I := Module.Free.ChooseBasisIndex k B
  let b : Module.Basis I k B := Module.Free.chooseBasis k B
  let basis := b.baseChange A
  suffices NoZeroDivisors (A ⊗[k] B) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra! h
  obtain ⟨i, hi⟩ : ∃ i, basis.repr x i ≠ 0 := by
    by_contra! hn
    apply h.1
    exact basis.repr.injective (Finsupp.ext fun j => by simp [hn j])
  obtain ⟨j, hj⟩ : ∃ j, basis.repr y j ≠ 0 := by
    by_contra! hn
    apply h.2
    exact basis.repr.injective (Finsupp.ext fun i => by simp [hn i])
  let a := basis.repr x
  let d := basis.repr y
  let s : Finset A := a.support.image a ∪ d.support.image d ∪ { (a i)⁻¹, (d j)⁻¹ }
  let C := Algebra.adjoin k (s : Set A)
  have : Algebra.FiniteType k C := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  obtain ⟨φ⟩ := specialize (k := k) (C := C)
  let lifts (r : I →₀ A) (hr : ∀ l ∈ r.support, r l ∈ C) : C ⊗[k] B :=
    ∑ l ∈ r.support.attach, (⟨r l, hr l l.property⟩ : C) ⊗ₜ[k] b l
  have ha (l) (hl : l ∈ a.support) : a l ∈ C :=
    Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hl)))
  have hd (l) (hl : l ∈ d.support) : d l ∈ C :=
    Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hl)))
  let F := Algebra.TensorProduct.map C.val (AlgHom.id k B)
  have hF : Function.Injective F :=
    TensorProduct.map_injective_of_flat_flat C.val.toLinearMap (LinearMap.id : B →ₗ[k] B)
      Subtype.val_injective Function.injective_id
  have liftF (z : A ⊗[k] B) (hr : ∀ l ∈ (basis.repr z).support, basis.repr z l ∈ C) :
      F (lifts (basis.repr z) hr) = z := by
    simp only [lifts, map_sum, F, Algebra.TensorProduct.map_tmul, Subalgebra.val_apply,
      AlgHom.id_apply]
    rw [Finset.sum_attach _ (fun i => (basis.repr z) i ⊗ₜ[k] b i)]
    simpa [basis, Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.baseChange_apply,
      TensorProduct.smul_tmul'] using basis.linearCombination_repr z
  have hp : lifts a ha * lifts d hd = 0 := by
    apply hF
    rw [map_mul, map_zero, liftF x ha, liftF y hd, hxy]
  let g := (Algebra.TensorProduct.lid k B).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id k B))
  have coeff (r : I →₀ A) (hr : ∀ l ∈ r.support, r l ∈ C) (l) (hl : l ∈ r.support) :
      b.repr (g (lifts r hr)) l = φ ⟨r l, hr l hl⟩ := by
    simp [g, lifts, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single (⟨l, hl⟩ : r.support)]
    · simp
    · intro q hq hne
      have hval : (q : I) ≠ l := fun e => hne (Subtype.ext e)
      simp [hval]
    · simp
  have nz (u : C) (hu : (u : A) ≠ 0) (hv : (u : A)⁻¹ ∈ C) : φ u ≠ 0 := by
    intro he
    have hh : u * (⟨(u : A)⁻¹, hv⟩ : C) = 1 := Subtype.ext (mul_inv_cancel₀ hu)
    have := congrArg φ hh
    simp [he] at this
  have nzLift (r : I →₀ A) (hr : ∀ l ∈ r.support, r l ∈ C) (l) (hl : r l ≠ 0)
      (hv : (r l)⁻¹ ∈ C) : g (lifts r hr) ≠ 0 := by
    intro he
    have hmem := Finsupp.mem_support_iff.mpr hl
    have hc := coeff r hr l hmem
    rw [he, map_zero, Finsupp.zero_apply] at hc
    exact nz ⟨r l, hr l hmem⟩ hl hv hc.symm
  have ni := nzLift a ha i hi (Algebra.subset_adjoin (by simp [s]))
  have nj := nzLift d hd j hj (Algebra.subset_adjoin (by simp [s]))
  exact (mul_ne_zero ni nj) (by simpa only [map_mul, map_zero] using congrArg g hp)

private theorem algebraic_map_injective {R T L : Type} [CommRing R] [Nontrivial R] [CommRing T]
    [IsDomain T] [CommRing L] [Algebra R T] [Algebra.IsAlgebraic R T]
    (f : T →+* L) (hf : Function.Injective (f.comp (algebraMap R T))) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra hn
  have root (p : Polynomial R) (hp : p ≠ 0) (hz : Polynomial.aeval x p = 0) : False := by
    induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
    | h n ih =>
      have hzero : p.coeff 0 = 0 := by
        apply hf
        have he := congrArg f hz
        rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hx,
          Polynomial.eval₂_at_zero] at he
        simpa using he
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hzero
      have hqn : q ≠ 0 := fun h => hp (by simp [hq, h])
      have hqr : Polynomial.aeval x q = 0 := by
        rw [hq, map_mul, Polynomial.aeval_X, mul_eq_zero] at hz
        exact hz.resolve_left hn
      apply ih q.natDegree _ q hqn hqr rfl
      rw [← hd, hq, Polynomial.natDegree_X_mul hqn]
      omega
  obtain ⟨p, hp, hz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := R) x
  exact root p hp hz

private theorem algebraic_in_adjoin
    {k A T ι κ : Type} [Field k] [Field A] [CommRing T] [Algebra k A] [Algebra k T]
    {a : ι → A} (ha : IsTranscendenceBasis k a) {z : κ → T} (f : A →ₐ[k] T)
    (hf : Function.Injective f) (hz : range (f ∘ a) ⊆ range z) (x : A) :
    IsAlgebraic (Algebra.adjoin k (range z)) (f x) := by
  let C := Algebra.adjoin k (range z)
  let D := Algebra.adjoin k (range a)
  have hle : D.map f ≤ C := by
    rw [AlgHom.map_adjoin]
    exact Algebra.adjoin_mono (by simpa [Set.range_comp] using hz)
  let g : D →ₐ[k] C :=
    (f.comp D.val).codRestrict C (fun d => hle ⟨d, d.property, rfl⟩)
  have := ha.isAlgebraic
  exact (Algebra.IsAlgebraic.isAlgebraic (R := D) x).ringHom_of_comp_eq
    g.toRingHom f.toRingHom (fun a b h => Subtype.ext (hf (congrArg Subtype.val h))) rfl

private theorem tensor_map_injective
    {k A B K ι κ : Type} [Field k] [Field A] [Field B] [Field K]
    [Algebra k A] [Algebra k B] [Algebra k K] [IsDomain (A ⊗[k] B)]
    {a : ι → A} {b : κ → B} (ha : IsTranscendenceBasis k a) (hb : IsTranscendenceBasis k b)
    (m : A ⊗[k] B →ₐ[k] K)
    (hm : AlgebraicIndependent k
      (Sum.elim (m ∘ (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) ∘ a)
        (m ∘ (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) ∘ b))) :
    Function.Injective m := by
  let L : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let R : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let z : ι ⊕ κ → A ⊗[k] B := Sum.elim (L ∘ a) (R ∘ b)
  let C := Algebra.adjoin k (range z)
  have hL (x : A) : IsAlgebraic C (L x) :=
    algebraic_in_adjoin ha L (RingHom.injective L.toRingHom)
      (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) x
  have hR (x : B) : IsAlgebraic C (R x) :=
    algebraic_in_adjoin hb R (RingHom.injective R.toRingHom)
      (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩) x
  have : Algebra.IsAlgebraic C (A ⊗[k] B) := ⟨fun x => by
    induction x with
    | zero => exact isAlgebraic_zero
    | add x y hx hy => exact hx.add hy
    | tmul x y =>
      have h := (hL x).mul (hR y)
      simpa [L, R, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul] using h⟩
  apply algebraic_map_injective (R := C) m.toRingHom
  have hm' : AlgebraicIndependent k (m ∘ z) := by
    convert hm using 1
    funext i
    cases i <;> rfl
  intro x y hxy
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial (ι ⊕ κ) k, MvPolynomial.aeval z p = (x : A ⊗[k] B) := by
    have hx : (x : A ⊗[k] B) ∈ Algebra.adjoin k (range z) := x.property
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    exact hx
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial (ι ⊕ κ) k, MvPolynomial.aeval z q = (y : A ⊗[k] B) := by
    have hy : (y : A ⊗[k] B) ∈ Algebra.adjoin k (range z) := y.property
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    exact hy
  have he : m.comp (MvPolynomial.aeval z) = MvPolynomial.aeval (m ∘ z) := by
    ext i
    simp
  have hpq : p = q := hm' (by
    change m (x : A ⊗[k] B) = m (y : A ⊗[k] B) at hxy
    rw [← hp, ← hq] at hxy
    exact DFunLike.congr_fun he p ▸ DFunLike.congr_fun he q ▸ hxy)
  exact Subtype.ext (hp.symm.trans (hpq ▸ hq))

private theorem algebraicIndependent_tensor_sum
    {k A B ι κ : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {a : ι → A} {b : κ → B} (ha : AlgebraicIndependent k a) (hb : AlgebraicIndependent k b) :
    AlgebraicIndependent k
      (Sum.elim ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) ∘ a)
        ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) ∘ b)) := by
  let L : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let R : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let P1 := MvPolynomial ι k
  let P2 := MvPolynomial κ k
  let toT : MvPolynomial (ι ⊕ κ) k →ₐ[k] P1 ⊗[k] P2 :=
    MvPolynomial.aeval (Sum.elim
      ((Algebra.TensorProduct.includeLeft : P1 →ₐ[k] P1 ⊗[k] P2) ∘ MvPolynomial.X)
      ((Algebra.TensorProduct.includeRight : P2 →ₐ[k] P1 ⊗[k] P2) ∘ MvPolynomial.X))
  let fromT : P1 ⊗[k] P2 →ₐ[k] MvPolynomial (ι ⊕ κ) k :=
    Algebra.TensorProduct.lift (MvPolynomial.rename Sum.inl) (MvPolynomial.rename Sum.inr)
      (fun _ _ => Commute.all _ _)
  have hleft : fromT.comp toT = AlgHom.id k (MvPolynomial (ι ⊕ κ) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;>
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, toT, fromT, MvPolynomial.aeval_X,
        Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one,
        mul_one, one_mul]
      exact MvPolynomial.rename_X _ _
  have htoT : Function.Injective toT :=
    Function.LeftInverse.injective (fun p => by
      have := DFunLike.congr_fun hleft p
      simpa using this)
  let ev : P1 ⊗[k] P2 →ₐ[k] A ⊗[k] B :=
    Algebra.TensorProduct.map (MvPolynomial.aeval a) (MvPolynomial.aeval b)
  have hev : Function.Injective ev :=
    TensorProduct.map_injective_of_flat_flat
      (MvPolynomial.aeval a).toLinearMap (MvPolynomial.aeval b).toLinearMap ha hb
  have hcomp : MvPolynomial.aeval (Sum.elim (L ∘ a) (R ∘ b)) = ev.comp toT := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;>
    · simp only [AlgHom.comp_apply, ev, toT, L, R, MvPolynomial.aeval_X, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
      rw [MvPolynomial.aeval_X]
  rw [AlgebraicIndependent, hcomp]
  exact hev.comp htoT

private theorem amalgam_embedding
    {k A B K ι κ : Type} [Field k] [Field A] [Field B] [Field K]
    [Algebra k A] [Algebra k B] [Algebra k K] [IsDomain (A ⊗[k] B)]
    {a : ι → A} {b : κ → B}
    (ha : IsTranscendenceBasis k a) (hb : IsTranscendenceBasis k b)
    (φ : A →ₐ[k] K) (ψ : B →ₐ[k] K)
    (hi : AlgebraicIndependent k (Sum.elim (φ ∘ a) (ψ ∘ b))) :
    ∃ j : FractionRing (A ⊗[k] B) →ₐ[k] K,
      (∀ x : A, j (algebraMap (A ⊗[k] B) _ (x ⊗ₜ[k] (1 : B))) = φ x) ∧
      (∀ y : B, j (algebraMap (A ⊗[k] B) _ ((1 : A) ⊗ₜ[k] y)) = ψ y) ∧
      (∀ (D : IntermediateField k K), (∀ x, φ x ∈ D) → (∀ y, ψ y ∈ D) → j.fieldRange ≤ D) := by
  let T := A ⊗[k] B
  let m : T →ₐ[k] K := Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _)
  have hm : Function.Injective m := by
    apply tensor_map_injective ha hb
    convert hi using 1
    funext i
    cases i <;> simp [m, Function.comp_def, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
  let j : FractionRing T →ₐ[k] K := IsFractionRing.liftAlgHom hm
  have hj (u : T) : j (algebraMap T (FractionRing T) u) = m u :=
    IsFractionRing.lift_algebraMap hm u
  refine ⟨j, fun x => ?_, fun y => ?_, ?_⟩
  · rw [hj]
    change Algebra.TensorProduct.lift φ ψ _ (x ⊗ₜ[k] (1 : B)) = φ x
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · rw [hj]
    change Algebra.TensorProduct.lift φ ψ _ ((1 : A) ⊗ₜ[k] y) = ψ y
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  · intro D hφ hψ _ hz
    obtain ⟨z, rfl⟩ := hz
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective T z
    change j (algebraMap T (FractionRing T) u / algebraMap T (FractionRing T) v) ∈ D
    rw [map_div₀]
    change j (algebraMap T (FractionRing T) u) / j (algebraMap T (FractionRing T) v) ∈ D
    rw [hj, hj]
    have mem (x : T) : m x ∈ D := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change Algebra.TensorProduct.lift φ ψ _ (a ⊗ₜ[k] b) ∈ D
        rw [Algebra.TensorProduct.lift_tmul]
        exact D.mul_mem (hφ a) (hψ b)
      | add x y u v => simpa only [map_add] using D.add_mem u v
    exact D.div_mem (mem u) (mem v)

private theorem extend_amalgam_pair
    {R A B K ι κ : Type} [Field R] [IsAlgClosed R] [Field A] [Field B] [Field K] [IsAlgClosed K]
    [Algebra R A] [Algebra R B] [Algebra R K]
    {a : ι → A} {b : κ → B}
    (ha : IsTranscendenceBasis R a) (hb : IsTranscendenceBasis R b)
    (φ₀ φ₁ : A →ₐ[R] K) (ψ₀ ψ₁ : B →ₐ[R] K)
    (hi₀ : AlgebraicIndependent R (Sum.elim (φ₀ ∘ a) (ψ₀ ∘ b)))
    (hi₁ : AlgebraicIndependent R (Sum.elim (φ₁ ∘ a) (ψ₁ ∘ b)))
    (D₀ D₁ : IntermediateField R K)
    (hφ₀ : ∀ x, φ₀ x ∈ D₀) (hψ₀ : ∀ y, ψ₀ y ∈ D₀)
    (hφ₁ : ∀ x, φ₁ x ∈ D₁) (hψ₁ : ∀ y, ψ₁ y ∈ D₁)
    (htr : ∀ C₀ C₁ : IntermediateField R K, C₀ ≤ D₀ → C₁ ≤ D₁ →
      Algebra.trdeg C₀ K = Algebra.trdeg C₁ K) :
    ∃ w : K ≃ₐ[R] K, (∀ x : A, w (φ₀ x) = φ₁ x) ∧ (∀ y : B, w (ψ₀ y) = ψ₁ y) := by
  classical
  have : IsDomain (A ⊗[R] B) := tensor_domain
  obtain ⟨j₀, hj₀A, hj₀B, hj₀D⟩ := amalgam_embedding ha hb φ₀ ψ₀ hi₀
  obtain ⟨j₁, hj₁A, hj₁B, hj₁D⟩ := amalgam_embedding ha hb φ₁ ψ₁ hi₁
  let e := (AlgEquiv.ofInjectiveField j₀).symm.trans (AlgEquiv.ofInjectiveField j₁)
  have htr_eq : Algebra.trdeg j₀.fieldRange K = Algebra.trdeg j₁.fieldRange K :=
    htr _ _ (hj₀D D₀ hφ₀ hψ₀) (hj₁D D₁ hφ₁ hψ₁)
  obtain ⟨g, hg⟩ := extend_ringEquiv e.toRingEquiv htr_eq
  have hcomm (r : R) : g (algebraMap R K r) = algebraMap R K r := by
    change g (algebraMap j₀.fieldRange K (algebraMap R j₀.fieldRange r)) = _
    rw [hg]
    exact congrArg (algebraMap j₁.fieldRange K) (e.commutes r)
  let w : K ≃ₐ[R] K := { g with commutes' := hcomm }
  have hw (x : FractionRing (A ⊗[R] B)) : w (j₀ x) = j₁ x := by
    have he := hg (AlgEquiv.ofInjectiveField j₀ x)
    change w (j₀ x) = ((e (AlgEquiv.ofInjectiveField j₀ x)) : j₁.fieldRange) at he
    simpa only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
      AlgEquiv.ofInjectiveField, AlgEquiv.ofInjective_apply] using he
  refine ⟨w, fun x => ?_, fun y => ?_⟩
  · rw [← hj₀A x, ← hj₁A x]
    exact hw _
  · rw [← hj₀B y, ← hj₁B y]
    exact hw _

end RingHelpers

section FieldFoundation
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private abbrev IF := IntermediateField k K

private def relTrdeg {A B : IF (k := k) (K := K)} (h : A ≤ B) : Cardinal :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  Algebra.trdeg A B

private def closedHull (A : IF (k := k) (K := K)) : IntermediateField k K :=
  (algebraicClosure A K).restrictScalars k

private theorem le_closedHull (A : IF (k := k) (K := K)) : A ≤ closedHull A :=
  fun x hx => mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : A))

private theorem closedHull_closed [IsAlgClosed K] (A : IF (k := k) (K := K)) :
    IsAlgClosed (closedHull A) :=
  (IsAlgClosure.isAlgClosed A : IsAlgClosed (algebraicClosure A K))

private theorem alg_mono {A B : IF (k := k) (K := K)} (h : A ≤ B) {x : K}
    (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  let : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  exact hx.tower_top B

private theorem closedHull_le [IsAlgClosed K] {A B : IF (k := k) (K := K)} (h : A ≤ B)
    (hc : IsAlgClosed B) : closedHull A ≤ B := by
  intro x hx
  have hx' := mem_algebraicClosure_iff.mpr (alg_mono h (mem_algebraicClosure_iff.mp hx))
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff B K).mpr hc] at hx'
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hx'
  exact z.2

private theorem closedHull_mono [IsAlgClosed K] {A B : IF (k := k) (K := K)} (h : A ≤ B) :
    closedHull A ≤ closedHull B :=
  closedHull_le (h.trans (le_closedHull B)) (closedHull_closed B)

private theorem closedHull_eq_self [IsAlgClosed K] {A : IF (k := k) (K := K)} (hc : IsAlgClosed A) :
    closedHull A = A :=
  le_antisymm (closedHull_le le_rfl hc) (le_closedHull A)

private theorem mem_shift (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) (x : K) :
    x ∈ A.map s.toAlgHom ↔ s.symm x ∈ A := by
  change (∃ y ∈ A, s y = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa
  · intro h
    exact ⟨s.symm x, h, s.apply_symm_apply x⟩

private theorem alg_shift (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) (x : K) :
    IsAlgebraic A x ↔ IsAlgebraic (A.map s.toAlgHom) (s x) := by
  let e := A.equivMap s.toAlgHom
  constructor
  · exact isAlgebraic_map_of_commutes e.toRingEquiv s.toRingEquiv (fun _ => rfl)
  · intro h
    have he (y : A.map s.toAlgHom) :
        s.symm (algebraMap _ K y) = algebraMap A K (e.symm y) := by
      apply s.injective
      rw [s.apply_symm_apply]
      exact (congrArg Subtype.val (e.apply_symm_apply y)).symm
    simpa using isAlgebraic_map_of_commutes e.symm.toRingEquiv s.symm.toRingEquiv he h

private theorem map_hull (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) :
    (closedHull A).map s.toAlgHom = closedHull (A.map s.toAlgHom) := by
  ext x
  rw [mem_shift]
  rw [show s.symm x ∈ closedHull A ↔ _ from mem_algebraicClosure_iff,
    show x ∈ closedHull (A.map s.toAlgHom) ↔ _ from mem_algebraicClosure_iff]
  simpa using alg_shift s A (s.symm x)

private theorem mem_iSup_of_directed {ι : Type} [Nonempty ι] {C : ι → IF (k := k) (K := K)}
    (h : Directed (· ≤ ·) C) {x : K} :
    x ∈ (⨆ i, C i) ↔ ∃ i, x ∈ C i := by
  change x ∈ ((⨆ i, C i : IntermediateField k K) : Set K) ↔ _
  rw [IntermediateField.coe_iSup_of_directed h]
  exact Set.mem_iUnion

private theorem alg_iSup_of_directed {ι : Type} [Nonempty ι] {C : ι → IF (k := k) (K := K)}
    (h : Directed (· ≤ ·) C) {x : K} :
    IsAlgebraic (⨆ i, C i : IntermediateField k K) x → ∃ i, IsAlgebraic (C i) x := by
  classical
  let J := ⨆ i, C i
  rintro ⟨p, hp, hpx⟩
  have fin_bound : ∀ s : Finset ℕ, ∃ i : ι, ∀ m ∈ s, (p.coeff m : K) ∈ C i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ⟨i₀, by simp⟩
    | insert a s _ ih =>
      obtain ⟨i₁, hi₁⟩ := ih
      obtain ⟨i₂, hi₂⟩ := (mem_iSup_of_directed h).mp (p.coeff a).property
      obtain ⟨i, h₁, h₂⟩ := h i₁ i₂
      refine ⟨i, fun m hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hms
      · exact h₂ hi₂
      · exact h₁ (hi₁ m hms)
  obtain ⟨i, hi⟩ := fin_bound p.support
  let hincl : C i →ₐ[k] J := IntermediateField.inclusion (le_iSup C i)
  have hrange : p ∈ (Polynomial.mapRingHom hincl.toRingHom).range := by
    rw [Polynomial.mem_map_range]
    intro m
    by_cases hm : m ∈ p.support
    · exact ⟨⟨_, hi m hm⟩, Subtype.ext rfl⟩
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hm]⟩
  obtain ⟨q, hq⟩ := hrange
  refine ⟨i, q, fun he => hp (hq ▸ he ▸ map_zero _), ?_⟩
  rw [← hq] at hpx
  change (Polynomial.aeval x) (q.map hincl.toRingHom) = 0 at hpx
  have hcomp : (algebraMap J K).comp hincl.toRingHom = algebraMap (C i) K := rfl
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] using hpx

private theorem isAlgClosed_iSup_of_directed [IsAlgClosed K] {ι : Type} [Nonempty ι]
    {C : ι → IF (k := k) (K := K)} (h : Directed (· ≤ ·) C)
    (hc : ∀ i, IsAlgClosed (C i)) : IsAlgClosed (⨆ i, C i : IntermediateField k K) := by
  rw [← IsAlgClosed.algebraicClosure_eq_bot_iff _ K]
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨i, hi⟩ := alg_iSup_of_directed h (mem_algebraicClosure_iff.mp hx)
  have hm := (closedHull_le (le_refl (C i)) (hc i))
    (show x ∈ closedHull (C i) from mem_algebraicClosure_iff.mpr hi)
  exact IntermediateField.mem_bot.mpr ⟨⟨x, le_iSup C i hm⟩, rfl⟩

private theorem map_iSup_eq_of_inv {ι : Type} [Nonempty ι] {C : ι → IF (k := k) (K := K)}
    (h : Directed (· ≤ ·) C) (s : K ≃ₐ[k] K) (hs : ∀ i, (C i).map s.toAlgHom = C i) :
    (⨆ i, C i : IntermediateField k K).map s.toAlgHom = ⨆ i, C i := by
  ext x
  rw [mem_shift, mem_iSup_of_directed h, mem_iSup_of_directed h]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← hs i, mem_shift]
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← hs i, mem_shift] at hi
    exact hi

private theorem isAlgClosed_bot [IsAlgClosed k] : IsAlgClosed (⊥ : IF (k := k) (K := K)) := by
  let e : (⊥ : IF (k := k) (K := K)) ≃+* k := (IntermediateField.botEquiv k K).toRingEquiv
  exact IsAlgClosed.of_ringEquiv k (⊥ : IF (k := k) (K := K)) e.symm

private theorem trdeg_bot : Algebra.trdeg k (⊥ : IF (k := k) (K := K)) = 0 := by
  have : Algebra.IsAlgebraic k (⊥ : IF (k := k) (K := K)) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp x.2
    have hx : x = algebraMap k (⊥ : IF (k := k) (K := K)) r := Subtype.ext hr.symm
    rw [hx]
    exact isAlgebraic_algebraMap r
  exact trdeg_eq_zero_iff.mpr inferInstance

private theorem card_add_lt_of_lt {a b κ : Cardinal} (hκ : ℵ₀ < κ) (ha : a < κ) (hb : b < κ) :
    a + b < κ := by
  rcases lt_or_ge (max a b) ℵ₀ with hm | hm
  · exact (Cardinal.add_lt_aleph0 (lt_of_le_of_lt (le_max_left _ _) hm)
      (lt_of_le_of_lt (le_max_right _ _) hm)).trans hκ
  · calc a + b ≤ max a b + max a b := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = max a b := Cardinal.add_eq_self hm
      _ < κ := max_lt ha hb

private theorem trdeg_of_lt_kappa (hK : ℵ₀ < Algebra.trdeg k K)
    {A : IF (k := k) (K := K)} (hA : Algebra.trdeg k A < Algebra.trdeg k K) :
    Algebra.trdeg A K = Algebra.trdeg k K := by
  have hsum : Algebra.trdeg k A + Algebra.trdeg A K = Algebra.trdeg k K :=
    trdeg_add_eq k A (A := K)
  apply le_antisymm
  · rw [← hsum]; exact le_add_self
  · by_contra! hlt
    have := card_add_lt_of_lt hK hA hlt
    rw [hsum] at this
    exact lt_irrefl _ this

private theorem relTrdeg_add {A B : IF (k := k) (K := K)} (h : A ≤ B) :
    Algebra.trdeg k A + relTrdeg h = Algebra.trdeg k B := by
  let : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (algebraMap A B).injective
  exact trdeg_add_eq k A (A := B)

private theorem relTrdeg_trans {A B C : IF (k := k) (K := K)} (h1 : A ≤ B) (h2 : B ≤ C) :
    relTrdeg h1 + relTrdeg h2 = relTrdeg (h1.trans h2) := by
  let : Algebra A B := (IntermediateField.inclusion h1).toRingHom.toAlgebra
  let : Algebra B C := (IntermediateField.inclusion h2).toRingHom.toAlgebra
  let : Algebra A C := (IntermediateField.inclusion (h1.trans h2)).toRingHom.toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (algebraMap A B).injective
  have : FaithfulSMul B C :=
    (faithfulSMul_iff_algebraMap_injective B C).mpr (algebraMap B C).injective
  exact trdeg_add_eq A B (A := C)

private theorem relTrdeg_mono {A B C : IF (k := k) (K := K)} (h1 : A ≤ B) (h2 : B ≤ C) :
    relTrdeg h1 ≤ relTrdeg (h1.trans h2) := by
  rw [← relTrdeg_trans h1 h2]
  exact le_self_add

private theorem isAlgebraic_over_sub {A B : IF (k := k) (K := K)} (h : A ≤ B)
    (halg : B ≤ closedHull A) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    Algebra.IsAlgebraic A B := by
  let : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  refine ⟨fun x => ?_⟩
  have hx : IsAlgebraic A (x : K) := mem_algebraicClosure_iff.mp (halg x.2)
  exact (isAlgebraic_algebraMap_iff (algebraMap B K).injective).mp hx

private theorem relTrdeg_eq_zero_of_le_closedHull {A B : IF (k := k) (K := K)} (h : A ≤ B)
    (halg : B ≤ closedHull A) : relTrdeg h = 0 := by
  let : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := isAlgebraic_over_sub h halg
  exact trdeg_eq_zero_iff.mpr this

private theorem trdeg_closedHull (A : IF (k := k) (K := K)) :
    Algebra.trdeg k (closedHull A) = Algebra.trdeg k A := by
  rw [← relTrdeg_add (le_closedHull A), relTrdeg_eq_zero_of_le_closedHull _ le_rfl, add_zero]

private theorem relTrdeg_closedHull {A B : IF (k := k) (K := K)} (h : A ≤ B) :
    relTrdeg (h.trans (le_closedHull B)) = relTrdeg h := by
  rw [← relTrdeg_trans h (le_closedHull B), relTrdeg_eq_zero_of_le_closedHull _ le_rfl, add_zero]

private theorem adjoin_restrict_le (A : IF (k := k) (K := K)) (S : Set K) :
    A ≤ (IntermediateField.adjoin A S).restrictScalars k :=
  fun x hx => (IntermediateField.adjoin A S).algebraMap_mem (⟨x, hx⟩ : A)

private theorem adjoin_restrict_eq_sup (A : IF (k := k) (K := K)) (S : Set K) :
    (IntermediateField.adjoin A S).restrictScalars k = A ⊔ IntermediateField.adjoin k S := by
  apply le_antisymm
  · intro x hx
    change x ∈ IntermediateField.adjoin A S at hx
    let D : IntermediateField A K :=
      { carrier := (A ⊔ IntermediateField.adjoin k S : IF (k := k) (K := K))
        mul_mem' := (A ⊔ IntermediateField.adjoin k S).mul_mem'
        add_mem' := (A ⊔ IntermediateField.adjoin k S).add_mem'
        inv_mem' := (A ⊔ IntermediateField.adjoin k S).inv_mem'
        algebraMap_mem' := fun r => (le_sup_left : A ≤ A ⊔ IntermediateField.adjoin k S) r.2 }
    have hle : IntermediateField.adjoin A S ≤ D :=
      IntermediateField.adjoin_le_iff.mpr (fun w hw =>
        (le_sup_right : IntermediateField.adjoin k S ≤ A ⊔ IntermediateField.adjoin k S)
          (IntermediateField.subset_adjoin k S hw))
    exact hle hx
  · exact sup_le (adjoin_restrict_le A S)
      (IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin A S))

private theorem trdeg_adjoin_le (A : IF (k := k) (K := K)) (S : Set K) :
    relTrdeg (adjoin_restrict_le A S) ≤ #S := by
  classical
  let L : IF (k := k) (K := K) := (IntermediateField.adjoin A S).restrictScalars k
  have hAL : A ≤ L := adjoin_restrict_le A S
  let : Algebra A L := (IntermediateField.inclusion hAL).toRingHom.toAlgebra
  let : IsScalarTower A L K := IsScalarTower.of_algebraMap_eq' rfl
  let P : Set (Set K) := { T | T ⊆ S ∧ AlgebraicIndepOn A id T }
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ t ∈ c, t ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset (fun t ht => (hc ht).1), ?_⟩,
      fun t ht => Set.subset_sUnion_of_mem ht⟩
    rw [AlgebraicIndepOn, AlgebraicIndependent]
    intro p q hpq
    by_contra hne
    let d := p - q
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
    have hdeval : MvPolynomial.aeval (fun x : (⋃₀ c : Set K) => (x : K)) d = 0 := by
      dsimp only [id] at hpq
      simp [d, hpq]
    have hfin : ∀ s : Finset (⋃₀ c : Set K),
        ∃ t ∈ c, ∀ x ∈ s, (x : K) ∈ t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        by_cases hce : c.Nonempty
        · obtain ⟨t, ht⟩ := hce
          exact ⟨t, ht, by simp⟩
        · exfalso
          have hsc : (⋃₀ c : Set K) = ∅ := by
            rw [Set.not_nonempty_iff_eq_empty.mp hce, Set.sUnion_empty]
          have : IsEmpty (⋃₀ c : Set K) := by
            rw [hsc]; exact Set.isEmpty_coe_sort.mpr rfl
          have hc0 : d = MvPolynomial.C (MvPolynomial.constantCoeff d) := by
            ext m
            by_cases hm : m = 0
            · subst hm
              rw [MvPolynomial.coeff_C, if_pos rfl]
              rfl
            · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
              obtain ⟨v, _⟩ := Finsupp.support_nonempty_iff.mpr hm
              exact False.elim (IsEmpty.false v)
          rw [hc0, MvPolynomial.aeval_C] at hdeval
          have hcc := (algebraMap A K).injective (by simpa using hdeval)
          exact hd0 (by rw [hc0, hcc, map_zero])
      | insert a s _ ih =>
        obtain ⟨t₁, ht₁c, ht₁⟩ := ih
        obtain ⟨t₂, ht₂c, hat₂⟩ := Set.mem_sUnion.mp a.2
        rcases hch.total ht₁c ht₂c with h12 | h21
        · refine ⟨t₂, ht₂c, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hat₂
          · exact h12 (ht₁ x hxs)
        · refine ⟨t₁, ht₁c, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact h21 hat₂
          · exact ht₁ x hxs
    obtain ⟨t, htc, ht⟩ := hfin d.vars
    let incl : t → (⋃₀ c : Set K) := fun x => ⟨x.1, Set.subset_sUnion_of_mem htc x.2⟩
    have hvars : ∀ v ∈ d.vars, v ∈ Set.range incl := fun v hv =>
      ⟨⟨v.1, ht v hv⟩, Subtype.ext rfl⟩
    obtain ⟨d', hd'⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range d incl
      (fun x y h => Subtype.ext (congrArg (Subtype.val : (⋃₀ c : Set K) → K) h)) hvars
    have hd'0 : d' ≠ 0 := fun h => hd0 (by rw [← hd', h, map_zero])
    have hd'eval : MvPolynomial.aeval (fun x : t => (x : K)) d' = 0 := by
      have : MvPolynomial.aeval (fun x : (⋃₀ c : Set K) => (x : K)) (MvPolynomial.rename incl d') =
          MvPolynomial.aeval (fun x : t => (x : K)) d' := by
        rw [MvPolynomial.aeval_rename]
        rfl
      rw [← this, hd', hdeval]
    have hzero := (hc htc).2 (hd'eval.trans (map_zero _).symm)
    exact hd'0 hzero
  obtain ⟨T, hTP, hmax⟩ := zorn_subset P hchain
  have hTS : T ⊆ S := hTP.1
  have hTind : AlgebraicIndepOn A id T := hTP.2
  have hS_alg : S ⊆ (closedHull ((IntermediateField.adjoin A T).restrictScalars k) : Set K) := by
    intro s hs
    by_cases hsT : s ∈ T
    · exact le_closedHull _ (IntermediateField.subset_adjoin A T hsT)
    · rw [SetLike.mem_coe]
      rw [show s ∈ closedHull ((IntermediateField.adjoin A T).restrictScalars k) ↔ _ from
        mem_algebraicClosure_iff]
      by_contra htr
      have htr' : Transcendental (IntermediateField.adjoin A T) s := htr
      have hins : AlgebraicIndepOn A id (insert s T) := by
        let f : ↑(insert s T) → K := fun x => x.1
        let sub : Set ↑(insert s T) := { x : ↑(insert s T) | x.1 ∈ T }
        rw [AlgebraicIndepOn]
        refine (AlgebraicIndependent.iff_adjoin_image (R := A) (x := f) sub).mpr ⟨?_, ?_⟩
        · let e : sub ≃ T :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, Or.inr y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact hTind.comp e e.injective
        · have himg : f '' sub = T := by
            ext z
            constructor
            · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
            · intro hz; exact ⟨⟨z, Or.inr hz⟩, hz, rfl⟩
          rw [himg]
          have hsing : AlgebraicIndependent (IntermediateField.adjoin A T)
              (fun _ : ↑(subᶜ : Set ↑(insert s T)) => s) := by
            let e : ↑(subᶜ : Set ↑(insert s T)) ≃ Unit :=
              { toFun := fun _ => ()
                invFun := fun _ => ⟨⟨s, Or.inl rfl⟩, hsT⟩
                left_inv := fun ⟨⟨w, hw⟩, hnw⟩ => by
                  rcases hw with rfl | hwT
                  · rfl
                  · exact False.elim (hnw hwT)
                right_inv := fun _ => rfl }
            have h1 : AlgebraicIndependent (IntermediateField.adjoin A T) (fun _ : Unit => s) :=
              (algebraicIndependent_singleton_iff (R := IntermediateField.adjoin A T)
                (x := fun _ : Unit => s) ()).mpr htr'
            exact h1.comp e e.injective
          have heq : (fun x : ↑(subᶜ : Set ↑(insert s T)) => f x.1) =
              (fun _ : ↑(subᶜ : Set ↑(insert s T)) => s) := by
            funext ⟨⟨w, hw⟩, hnw⟩
            rcases hw with rfl | hwT
            · rfl
            · exact False.elim (hnw hwT)
          rw [AlgebraicIndepOn, heq]
          exact IntermediateField.algebraicIndependent_adjoin_iff.mp hsing
      have hmemP : insert s T ∈ P := ⟨Set.insert_subset hs hTS, hins⟩
      have hsub := hmax hmemP (Set.subset_insert s T)
      exact hsT (hsub (Set.mem_insert s T))
  have hL_le : L ≤ closedHull ((IntermediateField.adjoin A T).restrictScalars k) := by
    let D := closedHull ((IntermediateField.adjoin A T).restrictScalars k)
    have hAD : A ≤ D := le_trans (adjoin_restrict_le A T) (le_closedHull _)
    intro x hx
    change x ∈ IntermediateField.adjoin A S at hx
    let D' : IntermediateField A K :=
      { carrier := D
        mul_mem' := D.mul_mem'
        add_mem' := D.add_mem'
        inv_mem' := D.inv_mem'
        algebraMap_mem' := fun a => hAD a.2 }
    have hleD' : IntermediateField.adjoin A S ≤ D' :=
      IntermediateField.adjoin_le_iff.mpr hS_alg
    exact hleD' hx
  let tL : T → L := fun x => ⟨x.1, IntermediateField.subset_adjoin A S (hTS x.2)⟩
  have htL_ind : AlgebraicIndependent A tL :=
    (algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl A)
      (algebraMap L K) (algebraMap L K).injective rfl).mp hTind
  have htL_alg : Algebra.IsAlgebraic (IntermediateField.adjoin A (range tL)) L := by
    let J := IntermediateField.adjoin A (range tL)
    let E := (IntermediateField.adjoin A T).restrictScalars k
    have hJE : (J.restrictScalars k).map L.val = E := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hzJ, rfl⟩
        have hmap : IntermediateField.map (IsScalarTower.toAlgHom A L K) J =
            IntermediateField.adjoin A T := by
          rw [IntermediateField.adjoin_map]
          congr 1
          ext w
          constructor
          · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩; exact hu
          · intro hw; exact ⟨tL ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
        have : z ∈ IntermediateField.map (IsScalarTower.toAlgHom A L K) J :=
          ⟨⟨z, hz⟩, hzJ, rfl⟩
        rw [hmap] at this
        exact this
      · intro hy
        change y ∈ IntermediateField.adjoin A T at hy
        have hmap : IntermediateField.map (IsScalarTower.toAlgHom A L K) J =
            IntermediateField.adjoin A T := by
          rw [IntermediateField.adjoin_map]
          congr 1
          ext w
          constructor
          · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩; exact hu
          · intro hw; exact ⟨tL ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
        rw [← hmap] at hy
        obtain ⟨z, hzJ, rfl⟩ := hy
        exact ⟨z, hzJ, rfl⟩
    let e := ((J.restrictScalars k).equivMap L.val).trans (IntermediateField.equivOfEq hJE)
    refine ⟨fun x => ?_⟩
    have hxE : IsAlgebraic E (x : K) := mem_algebraicClosure_iff.mp (hL_le x.2)
    exact hxE.of_ringHom_of_comp_eq e.toRingHom L.val.toRingHom e.surjective
      Subtype.val_injective rfl
  have htb : IsTranscendenceBasis A tL :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      ⟨htL_ind, IntermediateField.isAlgebraic_adjoin_iff_top.mp htL_alg⟩
  change Algebra.trdeg A L ≤ #S
  rw [← htb.cardinalMk_eq_trdeg]
  exact Cardinal.mk_le_mk_of_subset hTS

private theorem trdeg_adjoin_k_le (S : Set K) :
    Algebra.trdeg k (IntermediateField.adjoin k S) ≤ #S := by
  have h := trdeg_adjoin_le (k := k) (K := K) (⊥ : IF (k := k) (K := K)) S
  have heq : ((IntermediateField.adjoin (⊥ : IF (k := k) (K := K)) S).restrictScalars k :
      IF (k := k) (K := K)) = IntermediateField.adjoin k S := by
    rw [adjoin_restrict_eq_sup, bot_sup_eq]
  have hsum := relTrdeg_add (adjoin_restrict_le (⊥ : IF (k := k) (K := K)) S)
  rw [trdeg_bot, zero_add] at hsum
  rw [← heq, ← hsum]
  exact h

private theorem trdeg_sup_le (A B : IF (k := k) (K := K)) :
    Algebra.trdeg k (A ⊔ B : IF (k := k) (K := K)) ≤ Algebra.trdeg k A + Algebra.trdeg k B := by
  classical
  obtain ⟨ι₁, a, ha⟩ := exists_isTranscendenceBasis' k A
  obtain ⟨ι₂, b, hb⟩ := exists_isTranscendenceBasis' k B
  let S : Set K := range (fun i => (a i : K)) ∪ range (fun j => (b j : K))
  let E := IntermediateField.adjoin k S
  have hA : A ≤ closedHull E := by
    intro x hx
    have h1 : IsAlgebraic (IntermediateField.adjoin k (range a)) (⟨x, hx⟩ : A) :=
      ha.isAlgebraic_field.isAlgebraic ⟨x, hx⟩
    have h2 : IsAlgebraic (IntermediateField.adjoin k (range (fun i => (a i : K)))) x := by
      let J := IntermediateField.adjoin k (range a)
      have hJ : J.map A.val = IntermediateField.adjoin k (range (fun i => (a i : K))) := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
      let e := (J.equivMap A.val).trans (IntermediateField.equivOfEq hJ)
      exact h1.ringHom_of_comp_eq e.toRingHom A.val.toRingHom e.injective rfl
    have h3 : IntermediateField.adjoin k (range (fun i => (a i : K))) ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.subset_union_left.trans (IntermediateField.subset_adjoin k S))
    exact mem_algebraicClosure_iff.mpr (alg_mono h3 h2)
  have hB : B ≤ closedHull E := by
    intro x hx
    have h1 : IsAlgebraic (IntermediateField.adjoin k (range b)) (⟨x, hx⟩ : B) :=
      hb.isAlgebraic_field.isAlgebraic ⟨x, hx⟩
    have h2 : IsAlgebraic (IntermediateField.adjoin k (range (fun j => (b j : K)))) x := by
      let J := IntermediateField.adjoin k (range b)
      have hJ : J.map B.val = IntermediateField.adjoin k (range (fun j => (b j : K))) := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
      let e := (J.equivMap B.val).trans (IntermediateField.equivOfEq hJ)
      exact h1.ringHom_of_comp_eq e.toRingHom B.val.toRingHom e.injective rfl
    have h3 : IntermediateField.adjoin k (range (fun j => (b j : K))) ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.subset_union_right.trans (IntermediateField.subset_adjoin k S))
    exact mem_algebraicClosure_iff.mpr (alg_mono h3 h2)
  have hAB : (A ⊔ B : IF (k := k) (K := K)) ≤ closedHull E := sup_le hA hB
  calc Algebra.trdeg k (A ⊔ B : IF (k := k) (K := K))
      ≤ Algebra.trdeg k (closedHull E) := by
        rw [← relTrdeg_add hAB]; exact le_self_add
    _ = Algebra.trdeg k E := trdeg_closedHull E
    _ ≤ #S := trdeg_adjoin_k_le S
    _ ≤ #(range (fun i => (a i : K))) + #(range (fun j => (b j : K))) := Cardinal.mk_union_le _ _
    _ ≤ #ι₁ + #ι₂ := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ = Algebra.trdeg k A + Algebra.trdeg k B := by
        rw [ha.cardinalMk_eq_trdeg, hb.cardinalMk_eq_trdeg]

private theorem trdeg_iSup_le [IsAlgClosed K] {ι : Type} [Nonempty ι]
    {C : ι → IF (k := k) (K := K)} :
    Algebra.trdeg k (⨆ i, C i : IF (k := k) (K := K)) ≤
      Cardinal.sum (fun i => Algebra.trdeg k (C i)) := by
  classical
  have exB (i : ι) : ∃ B : Set K, B ⊆ (C i : Set K) ∧ #B = Algebra.trdeg k (C i) ∧
      C i ≤ closedHull (IntermediateField.adjoin k B) := by
    obtain ⟨α, a, ha⟩ := exists_isTranscendenceBasis' k (C i)
    refine ⟨range (fun j => (a j : K)), ?_, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩; exact (a j).2
    · have hinj : Function.Injective (fun j => (a j : K)) :=
        Subtype.val_injective.comp ha.1.injective
      rw [Cardinal.mk_range_eq _ hinj, ha.cardinalMk_eq_trdeg]
    · intro x hx
      have h1 : IsAlgebraic (IntermediateField.adjoin k (range a)) (⟨x, hx⟩ : C i) :=
        ha.isAlgebraic_field.isAlgebraic ⟨x, hx⟩
      let J := IntermediateField.adjoin k (range a)
      have hJ : J.map (C i).val = IntermediateField.adjoin k (range (fun j => (a j : K))) := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
      let e := (J.equivMap (C i).val).trans (IntermediateField.equivOfEq hJ)
      exact mem_algebraicClosure_iff.mpr
        (h1.ringHom_of_comp_eq e.toRingHom (C i).val.toRingHom e.injective rfl)
  choose B hBsub hBcard hBalg using exB
  let S : Set K := ⋃ i, B i
  let E := IntermediateField.adjoin k S
  have hle : (⨆ i, C i : IF (k := k) (K := K)) ≤ closedHull E := by
    refine iSup_le fun i => (hBalg i).trans (closedHull_mono ?_)
    exact IntermediateField.adjoin_le_iff.mpr
      ((Set.subset_iUnion B i).trans (IntermediateField.subset_adjoin k S))
  calc Algebra.trdeg k (⨆ i, C i : IF (k := k) (K := K))
      ≤ Algebra.trdeg k (closedHull E) := by
        rw [← relTrdeg_add hle]; exact le_self_add
    _ = Algebra.trdeg k E := trdeg_closedHull E
    _ ≤ #S := trdeg_adjoin_k_le S
    _ ≤ Cardinal.sum (fun i => #(B i)) := Cardinal.mk_iUnion_le_sum_mk
    _ = Cardinal.sum (fun i => Algebra.trdeg k (C i)) := by
        simp_rw [hBcard]

private theorem relTrdeg_iSup_le [IsAlgClosed K] {ι : Type} [Nonempty ι]
    {X : IF (k := k) (K := K)} {C : ι → IF (k := k) (K := K)} (hXC : ∀ i, X ≤ C i) :
    relTrdeg (show X ≤ (⨆ i, C i : IF (k := k) (K := K)) from
        (hXC (Classical.arbitrary ι)).trans (le_iSup C _)) ≤
      Cardinal.sum (fun i => relTrdeg (hXC i)) := by
  classical
  have exB (i : ι) : ∃ B : Set K, B ⊆ (C i : Set K) ∧ #B = relTrdeg (hXC i) ∧
      C i ≤ closedHull ((IntermediateField.adjoin X B).restrictScalars k) := by
    let : Algebra X (C i) := (IntermediateField.inclusion (hXC i)).toRingHom.toAlgebra
    let : IsScalarTower X (C i) K := IsScalarTower.of_algebraMap_eq' rfl
    have : FaithfulSMul X (C i) :=
      (faithfulSMul_iff_algebraMap_injective X (C i)).mpr (algebraMap X (C i)).injective
    obtain ⟨α, a, ha⟩ := exists_isTranscendenceBasis' X (C i)
    refine ⟨range (fun j => (a j : K)), ?_, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩; exact (a j).2
    · have hinj : Function.Injective (fun j => (a j : K)) :=
        Subtype.val_injective.comp ha.1.injective
      rw [Cardinal.mk_range_eq _ hinj, ha.cardinalMk_eq_trdeg]
      rfl
    · intro x hx
      have h1 : IsAlgebraic (IntermediateField.adjoin X (range a)) (⟨x, hx⟩ : C i) :=
        ha.isAlgebraic_field.isAlgebraic ⟨x, hx⟩
      let J := IntermediateField.adjoin X (range a)
      have hJ : (J.restrictScalars k).map (C i).val =
          (IntermediateField.adjoin X (range (fun j => (a j : K)))).restrictScalars k := by
        ext y
        constructor
        · rintro ⟨z, hzJ, rfl⟩
          have hmap : IntermediateField.map (IsScalarTower.toAlgHom X (C i) K) J =
              IntermediateField.adjoin X (range (fun j => (a j : K))) := by
            rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
          have : (z : K) ∈ IntermediateField.map (IsScalarTower.toAlgHom X (C i) K) J :=
            ⟨z, hzJ, rfl⟩
          rw [hmap] at this
          exact this
        · intro hy
          have hmap : IntermediateField.map (IsScalarTower.toAlgHom X (C i) K) J =
              IntermediateField.adjoin X (range (fun j => (a j : K))) := by
            rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
          rw [← hmap] at hy
          obtain ⟨z, hzJ, rfl⟩ := hy
          exact ⟨z, hzJ, rfl⟩
      let e := ((J.restrictScalars k).equivMap (C i).val).trans (IntermediateField.equivOfEq hJ)
      exact mem_algebraicClosure_iff.mpr
        (h1.ringHom_of_comp_eq e.toRingHom (C i).val.toRingHom e.injective rfl)
  choose B hBsub hBcard hBalg using exB
  let S : Set K := ⋃ i, B i
  let E : IF (k := k) (K := K) := (IntermediateField.adjoin X S).restrictScalars k
  have hXE : X ≤ E := adjoin_restrict_le X S
  have hle : (⨆ i, C i : IF (k := k) (K := K)) ≤ closedHull E := by
    refine iSup_le fun i => (hBalg i).trans (closedHull_mono ?_)
    intro z hz
    have hsub : IntermediateField.adjoin X (B i) ≤ IntermediateField.adjoin X S :=
      IntermediateField.adjoin_le_iff.mpr
        ((Set.subset_iUnion B i).trans (IntermediateField.subset_adjoin X S))
    exact hsub hz
  have hXsup : X ≤ (⨆ i, C i : IF (k := k) (K := K)) :=
    (hXC (Classical.arbitrary ι)).trans (le_iSup C _)
  calc relTrdeg hXsup
      ≤ relTrdeg (hXsup.trans hle) := relTrdeg_mono hXsup hle
    _ = relTrdeg (hXE.trans (le_closedHull E)) := rfl
    _ = relTrdeg hXE := relTrdeg_closedHull hXE
    _ ≤ #S := trdeg_adjoin_le X S
    _ ≤ Cardinal.sum (fun i => #(B i)) := Cardinal.mk_iUnion_le_sum_mk
    _ = Cardinal.sum (fun i => relTrdeg (hXC i)) := by
        simp_rw [hBcard]

private theorem basis_of_hull_over {X : IF (k := k) (K := K)} {ι : Type} {a : ι → K}
    (ha : AlgebraicIndependent X a) :
    let E : IF (k := k) (K := K) := (IntermediateField.adjoin X (range a)).restrictScalars k
    let A := closedHull E
    have hXA : X ≤ A := le_trans (adjoin_restrict_le X (range a)) (le_closedHull E)
    letI := (IntermediateField.inclusion hXA).toRingHom.toAlgebra
    IsTranscendenceBasis X (fun i => (⟨a i, le_closedHull E
      (IntermediateField.subset_adjoin X (range a) (mem_range_self i))⟩ : A)) := by
  dsimp only
  let E : IF (k := k) (K := K) := (IntermediateField.adjoin X (range a)).restrictScalars k
  let A := closedHull E
  have hXA : X ≤ A := le_trans (adjoin_restrict_le X (range a)) (le_closedHull E)
  let : Algebra X A := (IntermediateField.inclusion hXA).toRingHom.toAlgebra
  let : IsScalarTower X A K := IsScalarTower.of_algebraMap_eq' rfl
  let b (i : ι) : A := ⟨a i, le_closedHull E
    (IntermediateField.subset_adjoin X (range a) (mem_range_self i))⟩
  change IsTranscendenceBasis X b
  let J := IntermediateField.adjoin X (range b)
  have hj : (J.restrictScalars k).map A.val = E := by
    ext y
    constructor
    · rintro ⟨z, hzJ, rfl⟩
      have hmap : IntermediateField.map (IsScalarTower.toAlgHom X A K) J =
          IntermediateField.adjoin X (range a) := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
      have : (z : K) ∈ IntermediateField.map (IsScalarTower.toAlgHom X A K) J :=
        ⟨z, hzJ, rfl⟩
      rw [hmap] at this
      exact this
    · intro hy
      change y ∈ IntermediateField.adjoin X (range a) at hy
      have hmap : IntermediateField.map (IsScalarTower.toAlgHom X A K) J =
          IntermediateField.adjoin X (range a) := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
      rw [← hmap] at hy
      obtain ⟨z, hzJ, rfl⟩ := hy
      exact ⟨z, hzJ, rfl⟩
  let e := ((J.restrictScalars k).equivMap A.val).trans (IntermediateField.equivOfEq hj)
  have hJA : Algebra.IsAlgebraic J A :=
    ⟨fun x => (show IsAlgebraic E (x : K) from mem_algebraicClosure_iff.mp x.property)
      |>.of_ringHom_of_comp_eq e.toRingHom A.val.toRingHom e.surjective
        Subtype.val_injective rfl⟩
  apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
  exact ⟨(algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl X)
    (algebraMap A K) (algebraMap A K).injective rfl).mp ha,
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hJA⟩

private theorem iso_accept [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    {X Y₁ Y₂ : IF (k := k) (K := K)}
    (h1 : X ≤ Y₁) (h2 : X ≤ Y₂)
    (hY₁c : IsAlgClosed Y₁) (hY₂c : IsAlgClosed Y₂)
    (hXlt : Algebra.trdeg k X < Algebra.trdeg k K)
    (hY₁tr : relTrdeg h1 = ℵ₀) (hY₂tr : relTrdeg h2 = ℵ₀)
    (f : X ≃ₐ[k] X) :
    ∃ f' : K ≃ₐ[k] K, (∀ x : X, f' x = f x) ∧ Y₁.map f'.toAlgHom = Y₂ := by
  let : Algebra X Y₁ := (IntermediateField.inclusion h1).toRingHom.toAlgebra
  let : Algebra X Y₂ := (IntermediateField.inclusion h2).toRingHom.toAlgebra
  have htr12 : Algebra.trdeg X Y₁ = Algebra.trdeg X Y₂ := hY₁tr.trans hY₂tr.symm
  obtain ⟨e, he⟩ := extend_ringEquiv (R := X) (S := X) (L := Y₁) (T := Y₂) f.toRingEquiv htr12
  have hY₁lt : Algebra.trdeg k Y₁ < Algebra.trdeg k K := by
    rw [← relTrdeg_add h1, hY₁tr]
    exact card_add_lt_of_lt hK hXlt hK
  have hY₂lt : Algebra.trdeg k Y₂ < Algebra.trdeg k K := by
    rw [← relTrdeg_add h2, hY₂tr]
    exact card_add_lt_of_lt hK hXlt hK
  have htrK : Algebra.trdeg Y₁ K = Algebra.trdeg Y₂ K :=
    (trdeg_of_lt_kappa hK hY₁lt).trans (trdeg_of_lt_kappa hK hY₂lt).symm
  obtain ⟨g, hg⟩ := extend_ringEquiv e htrK
  have hcomm (r : k) : g (algebraMap k K r) = algebraMap k K r := by
    change g (algebraMap Y₁ K (algebraMap X Y₁ (algebraMap k X r))) = _
    rw [hg, he]
    exact congrArg (algebraMap Y₂ K) (congrArg (algebraMap X Y₂) (f.commutes r))
  let f' : K ≃ₐ[k] K := { g with commutes' := hcomm }
  refine ⟨f', fun x => ?_, ?_⟩
  · change g (algebraMap Y₁ K (algebraMap X Y₁ x)) = _
    rw [hg, he]
    rfl
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change g (algebraMap Y₁ K ⟨z, hz⟩) ∈ Y₂
      rw [hg]
      exact (e ⟨z, hz⟩).2
    · intro hy
      refine ⟨(e.symm ⟨y, hy⟩ : K), (e.symm ⟨y, hy⟩).2, ?_⟩
      change g (algebraMap Y₁ K (e.symm ⟨y, hy⟩)) = y
      rw [hg]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

private theorem amalgam_global [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    {X Y₁ Y₂ : IF (k := k) (K := K)}
    (h1 : X ≤ Y₁) (h2 : X ≤ Y₂)
    (hXc : IsAlgClosed X)
    (hY₁lt : Algebra.trdeg k Y₁ < Algebra.trdeg k K)
    (hY₂lt : Algebra.trdeg k Y₂ < Algebra.trdeg k K)
    (a : ℕ → Y₁) (b : ℕ → Y₂)
    (ha : letI := (IntermediateField.inclusion h1).toRingHom.toAlgebra; IsTranscendenceBasis X a)
    (hb : letI := (IntermediateField.inclusion h2).toRingHom.toAlgebra; IsTranscendenceBasis X b)
    (hind : AlgebraicIndependent X (Sum.elim (fun n => (a n : K)) (fun n => (b n : K))))
    (u : X ≃ₐ[k] X) (u₁ : Y₁ ≃ₐ[k] Y₁) (u₂ : Y₂ ≃ₐ[k] Y₂)
    (hu₁ : ∀ x : X, (u₁ ⟨x, h1 x.2⟩ : K) = u x)
    (hu₂ : ∀ x : X, (u₂ ⟨x, h2 x.2⟩ : K) = u x) :
    ∃ u' : K ≃ₐ[k] K, (∀ y : Y₁, u' y = u₁ y) ∧ (∀ y : Y₂, u' y = u₂ y) := by
  classical
  let : Algebra X Y₁ := (IntermediateField.inclusion h1).toRingHom.toAlgebra
  let : Algebra X Y₂ := (IntermediateField.inclusion h2).toRingHom.toAlgebra
  let : IsScalarTower X Y₁ K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower X Y₂ K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsDomain (Y₁ ⊗[X] Y₂) := tensor_domain
  obtain ⟨g₀, hg₀⟩ := extend_ringEquiv u.toRingEquiv
    (rfl : Algebra.trdeg X K = Algebra.trdeg X K)
  have hg₀_comm (r : k) : g₀ (algebraMap k K r) = algebraMap k K r := by
    change g₀ (algebraMap X K (algebraMap k X r)) = _
    rw [hg₀]
    exact congrArg (algebraMap X K) (u.commutes r)
  let u₀ : K ≃ₐ[k] K := { g₀ with commutes' := hg₀_comm }
  have hu₀X (x : X) : u₀ x = u x := hg₀ x
  have hu₀symmX (x : X) : u₀.symm (u x) = x := by
    rw [← hu₀X x, u₀.symm_apply_apply]
  let incl₁ : Y₁ →ₐ[X] K := IsScalarTower.toAlgHom X Y₁ K
  let incl₂ : Y₂ →ₐ[X] K := IsScalarTower.toAlgHom X Y₂ K
  let m₀ : Y₁ ⊗[X] Y₂ →ₐ[X] K :=
    Algebra.TensorProduct.lift incl₁ incl₂ (fun _ _ => Commute.all _ _)
  have hm₀ : Function.Injective m₀ := by
    apply tensor_map_injective ha hb m₀
    convert hind using 1
    funext i
    cases i <;> simp [m₀, incl₁, incl₂, Function.comp_def,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
  have ha' : AlgebraicIndependent X (u₁ ∘ a) := by
    have hcomp : (algebraMap X Y₁).comp u.toRingEquiv.toRingHom =
        u₁.toRingHom.comp (algebraMap X Y₁) := by
      ext x
      exact (hu₁ x).symm
    exact (algebraicIndependent_ringHom_iff_of_comp_eq u.toRingEquiv u₁.toRingHom u₁.injective
      hcomp).mpr ha.1
  have hb' : AlgebraicIndependent X (u₂ ∘ b) := by
    have hcomp : (algebraMap X Y₂).comp u.toRingEquiv.toRingHom =
        u₂.toRingHom.comp (algebraMap X Y₂) := by
      ext x
      exact (hu₂ x).symm
    exact (algebraicIndependent_ringHom_iff_of_comp_eq u.toRingEquiv u₂.toRingHom u₂.injective
      hcomp).mpr hb.1
  have htens := algebraicIndependent_tensor_sum (k := X) ha' hb'
  have hind_u : AlgebraicIndependent X
      (Sum.elim (fun n => (u₁ (a n) : K)) (fun n => (u₂ (b n) : K))) := by
    have hcomp : (algebraMap X K).comp (RingEquiv.refl X).toRingHom =
        m₀.toRingHom.comp (algebraMap X (Y₁ ⊗[X] Y₂)) := by
      ext x
      exact (m₀.commutes x).symm
    have h1 := (algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl X)
      m₀.toRingHom hm₀ hcomp).mpr htens
    convert h1 using 1
    funext i
    cases i <;> simp [m₀, incl₁, incl₂, Function.comp_def,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
  let φ₁ : Y₁ →ₐ[X] K :=
    { toRingHom := u₀.symm.toRingHom.comp (Y₁.val.toRingHom.comp u₁.toRingHom)
      commutes' := fun x => by
        change u₀.symm (u₁ ⟨x, h1 x.2⟩ : K) = x
        rw [hu₁ x, hu₀symmX x] }
  let φ₂ : Y₂ →ₐ[X] K :=
    { toRingHom := u₀.symm.toRingHom.comp (Y₂.val.toRingHom.comp u₂.toRingHom)
      commutes' := fun x => by
        change u₀.symm (u₂ ⟨x, h2 x.2⟩ : K) = x
        rw [hu₂ x, hu₀symmX x] }
  have hind_phi : AlgebraicIndependent X (Sum.elim (φ₁ ∘ a) (φ₂ ∘ b)) := by
    have hcomp : (algebraMap X K).comp u.symm.toRingEquiv.toRingHom =
        u₀.symm.toRingHom.comp (algebraMap X K) := by
      ext x
      apply u₀.injective
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change u₀ (u.symm x) = u₀ (u₀.symm x)
      rw [u₀.apply_symm_apply, hu₀X (u.symm x), u.apply_symm_apply]
    have h1 := (algebraicIndependent_ringHom_iff_of_comp_eq u.symm.toRingEquiv
      u₀.symm.toRingHom u₀.symm.injective hcomp).mpr hind_u
    convert h1 using 1
    funext i
    cases i <;> rfl
  let S₀ : IF (k := k) (K := K) := Y₁ ⊔ Y₂
  let S₁ : IF (k := k) (K := K) := S₀.map u₀.symm.toAlgHom
  let D₀ : IntermediateField X K :=
    { carrier := S₀
      mul_mem' := S₀.mul_mem'
      add_mem' := S₀.add_mem'
      inv_mem' := S₀.inv_mem'
      algebraMap_mem' := fun x => (le_sup_left : Y₁ ≤ S₀) (h1 x.2) }
  let D₁ : IntermediateField X K :=
    { carrier := S₁
      mul_mem' := S₁.mul_mem'
      add_mem' := S₁.add_mem'
      inv_mem' := S₁.inv_mem'
      algebraMap_mem' := fun x => ⟨(u x : K), (le_sup_left : Y₁ ≤ S₀) (h1 (u x).2), hu₀symmX x⟩ }
  have hS₀_lt : Algebra.trdeg k S₀ < Algebra.trdeg k K :=
    lt_of_le_of_lt (trdeg_sup_le Y₁ Y₂) (card_add_lt_of_lt hK hY₁lt hY₂lt)
  have hS₁_lt : Algebra.trdeg k S₁ < Algebra.trdeg k K := by
    have heq : Algebra.trdeg k S₁ = Algebra.trdeg k S₀ := (S₀.equivMap u₀.symm.toAlgHom).symm.trdeg_eq
    exact heq ▸ hS₀_lt
  obtain ⟨w, hw1, hw2⟩ := extend_amalgam_pair ha hb incl₁ φ₁ incl₂ φ₂ hind hind_phi D₀ D₁
    (fun y => (le_sup_left : Y₁ ≤ S₀) y.2)
    (fun y => (le_sup_right : Y₂ ≤ S₀) y.2)
    (fun y => ⟨(u₁ y : K), (le_sup_left : Y₁ ≤ S₀) (u₁ y).2, rfl⟩)
    (fun y => ⟨(u₂ y : K), (le_sup_right : Y₂ ≤ S₀) (u₂ y).2, rfl⟩)
    (fun C₀ C₁ hC₀ hC₁ => by
      have h0 : C₀.restrictScalars k ≤ S₀ := fun z hz => hC₀ hz
      have h1' : C₁.restrictScalars k ≤ S₁ := fun z hz => hC₁ hz
      have h0lt : Algebra.trdeg k (C₀.restrictScalars k) < Algebra.trdeg k K :=
        lt_of_le_of_lt (by rw [← relTrdeg_add h0]; exact le_self_add) hS₀_lt
      have h1lt : Algebra.trdeg k (C₁.restrictScalars k) < Algebra.trdeg k K :=
        lt_of_le_of_lt (by rw [← relTrdeg_add h1']; exact le_self_add) hS₁_lt
      exact (trdeg_of_lt_kappa hK h0lt).trans (trdeg_of_lt_kappa hK h1lt).symm)
  let wk : K ≃ₐ[k] K := w.restrictScalars k
  refine ⟨u₀ * wk, fun y => ?_, fun y => ?_⟩
  · change u₀ (w (incl₁ y)) = u₁ y
    rw [hw1 y]
    change u₀ (u₀.symm (u₁ y : K)) = u₁ y
    exact u₀.apply_symm_apply _
  · change u₀ (w (incl₂ y)) = u₂ y
    rw [hw2 y]
    change u₀ (u₀.symm (u₂ y : K)) = u₂ y
    exact u₀.apply_symm_apply _

private theorem iteration [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    {X B : IF (k := k) (K := K)} (hXB : X ≤ B)
    (hBlt : Algebra.trdeg k B < Algebra.trdeg k K)
    (hXBtr : relTrdeg hXB ≤ ℵ₀)
    (a : K) {m : ℕ} (σ : Fin m → K ≃ₐ[k] K)
    (hinv : ∀ i, X.map (σ i).toAlgHom = X) :
    ∃ (Y : IF (k := k) (K := K)) (hBY : B ≤ Y),
      IsAlgClosed Y ∧ relTrdeg hBY = ℵ₀ ∧ a ∈ Y ∧ ∀ i, Y.map (σ i).toAlgHom = Y := by
  classical
  have hBK : Algebra.trdeg B K = Algebra.trdeg k K := trdeg_of_lt_kappa hK hBlt
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' B K
  have hinf : Infinite ι := Cardinal.infinite_iff.mpr (by
    rw [hb.cardinalMk_eq_trdeg, hBK]; exact le_of_lt hK)
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let t : ℕ → K := fun n => b (emb n)
  have ht : AlgebraicIndependent B t := hb.1.comp emb emb.injective
  let : Algebra X B := (IntermediateField.inclusion hXB).toRingHom.toAlgebra
  let : IsScalarTower X B K := IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul X B :=
    (faithfulSMul_iff_algebraMap_injective X B).mpr (algebraMap X B).injective
  obtain ⟨α, gB, hgB⟩ := exists_isTranscendenceBasis' X B
  let SB : Set K := range (fun j => (gB j : K))
  have hSB_cnt : SB.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    have h1 : #SB ≤ #α := Cardinal.mk_range_le
    rw [hgB.cardinalMk_eq_trdeg] at h1
    exact h1.trans hXBtr
  have hB_le_SB : B ≤ closedHull ((IntermediateField.adjoin X SB).restrictScalars k) := by
    intro x hx
    have h1 : IsAlgebraic (IntermediateField.adjoin X (range gB)) (⟨x, hx⟩ : B) :=
      hgB.isAlgebraic_field.isAlgebraic ⟨x, hx⟩
    let J := IntermediateField.adjoin X (range gB)
    have hJ : (J.restrictScalars k).map B.val =
        (IntermediateField.adjoin X SB).restrictScalars k := by
      ext y
      constructor
      · rintro ⟨z, hzJ, rfl⟩
        have hmap : IntermediateField.map (IsScalarTower.toAlgHom X B K) J =
            IntermediateField.adjoin X SB := by
          rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
        have : (z : K) ∈ IntermediateField.map (IsScalarTower.toAlgHom X B K) J :=
          ⟨z, hzJ, rfl⟩
        rw [hmap] at this
        exact this
      · intro hy
        have hmap : IntermediateField.map (IsScalarTower.toAlgHom X B K) J =
            IntermediateField.adjoin X SB := by
          rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
        rw [← hmap] at hy
        obtain ⟨z, hzJ, rfl⟩ := hy
        exact ⟨z, hzJ, rfl⟩
    let e := ((J.restrictScalars k).equivMap B.val).trans (IntermediateField.equivOfEq hJ)
    exact mem_algebraicClosure_iff.mpr
      (h1.ringHom_of_comp_eq e.toRingHom B.val.toRingHom e.injective rfl)
  let U : ℕ → Set K := Nat.rec (({a} ∪ range t) ∪ SB) (fun _ S =>
    S ∪ (⋃ i : Fin m, (σ i) '' S) ∪ (⋃ i : Fin m, (σ i).symm '' S))
  have hU_cnt : ∀ n, (U n).Countable := by
    intro n
    induction n with
    | zero => exact ((Set.countable_singleton a).union (Set.countable_range t)).union hSB_cnt
    | succ n ih =>
      exact (ih.union (Set.countable_iUnion fun i => ih.image _)).union
        (Set.countable_iUnion fun i => ih.image _)
  let W : Set K := ⋃ n, U n
  have hW_cnt : W.Countable := Set.countable_iUnion hU_cnt
  have hW_inv (i : Fin m) : (σ i).toAlgHom '' W = W := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨y, hn, rfl⟩⟩))⟩
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      refine ⟨(σ i).symm x, Set.mem_iUnion.mpr ⟨n + 1,
        Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨x, hn, rfl⟩⟩)⟩, (σ i).apply_symm_apply x⟩
  let E : IF (k := k) (K := K) := (IntermediateField.adjoin X W).restrictScalars k
  let Y := closedHull E
  have hXE : X ≤ E := adjoin_restrict_le X W
  have hXY : X ≤ Y := le_trans hXE (le_closedHull E)
  have hSBW : SB ⊆ W := fun z hz => Set.mem_iUnion.mpr ⟨0, Or.inr hz⟩
  have hBY : B ≤ Y := hB_le_SB.trans (closedHull_mono (by
    intro z hz
    exact (IntermediateField.adjoin_le_iff.mpr
      (hSBW.trans (IntermediateField.subset_adjoin X W)) :
      IntermediateField.adjoin X SB ≤ IntermediateField.adjoin X W) hz))
  have haW : a ∈ W := Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩
  have haY : a ∈ Y := le_closedHull E (IntermediateField.subset_adjoin X W haW)
  have htrXY_le : relTrdeg hXY ≤ ℵ₀ := by
    rw [relTrdeg_closedHull hXE]
    exact (trdeg_adjoin_le X W).trans (Cardinal.le_aleph0_iff_set_countable.mpr hW_cnt)
  have htr_le : relTrdeg hBY ≤ ℵ₀ := by
    have hsum := relTrdeg_trans hXB hBY
    exact (le_add_self.trans hsum.le).trans htrXY_le
  have htr_ge : ℵ₀ ≤ relTrdeg hBY := by
    let : Algebra B Y := (IntermediateField.inclusion hBY).toRingHom.toAlgebra
    let : IsScalarTower B Y K := IsScalarTower.of_algebraMap_eq' rfl
    let tY : ℕ → Y := fun n =>
      ⟨t n, le_closedHull E (IntermediateField.subset_adjoin X W
        (Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr ⟨n, rfl⟩)⟩))⟩
    have htY : AlgebraicIndependent B tY :=
      (algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl B)
        (algebraMap Y K) (algebraMap Y K).injective rfl).mp ht
    simpa [relTrdeg] using htY.cardinalMk_le_trdeg
  refine ⟨Y, hBY, closedHull_closed E, le_antisymm htr_le htr_ge, haY, fun i => ?_⟩
  dsimp only [Y, E]
  rw [map_hull, adjoin_restrict_eq_sup, IntermediateField.map_sup, hinv i,
    IntermediateField.adjoin_map, hW_inv i]

private theorem imageInd [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    (τ : K ≃ₐ[k] K)
    (hmove : ∀ D : IF (k := k) (K := K), IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, τ a])
    {X : IF (k := k) (K := K)} (hXlt : Algebra.trdeg k X < Algebra.trdeg k K)
    (hinv : X.map τ.toAlgHom = X) :
    ∃ (Y₁ : IF (k := k) (K := K)) (h1 : X ≤ Y₁) (h2 : X ≤ Y₁.map τ.toAlgHom)
      (a : ℕ → Y₁),
      IsAlgClosed Y₁ ∧ IsAlgClosed (Y₁.map τ.toAlgHom) ∧
      relTrdeg h1 = ℵ₀ ∧ relTrdeg h2 = ℵ₀ ∧
      (letI := (IntermediateField.inclusion h1).toRingHom.toAlgebra; IsTranscendenceBasis X a) ∧
      (letI := (IntermediateField.inclusion h2).toRingHom.toAlgebra;
        IsTranscendenceBasis X (fun n => (⟨τ (a n), ⟨a n, (a n).2, rfl⟩⟩ : Y₁.map τ.toAlgHom))) ∧
      AlgebraicIndependent X (Sum.elim (fun n => (a n : K)) (fun n => τ (a n))) := by
  classical
  have step (n : ℕ) (prev : Fin n → K) :
      ∃ x : K, AlgebraicIndependent
        (closedHull ((IntermediateField.adjoin X
          (range prev ∪ range (τ ∘ prev))).restrictScalars k)) ![x, τ x] := by
    let S : Set K := range prev ∪ range (τ ∘ prev)
    let E : IF (k := k) (K := K) := (IntermediateField.adjoin X S).restrictScalars k
    let D := closedHull E
    have hXE : X ≤ E := adjoin_restrict_le X S
    have hSlt : #S < Algebra.trdeg k K := by
      have hfin : S.Finite := (Set.finite_range prev).union (Set.finite_range (τ ∘ prev))
      exact (Cardinal.lt_aleph0_iff_set_finite.mpr hfin).trans hK
    have hDlt : Algebra.trdeg k D < Algebra.trdeg k K := by
      rw [trdeg_closedHull E, ← relTrdeg_add hXE]
      exact card_add_lt_of_lt hK hXlt ((trdeg_adjoin_le X S).trans_lt hSlt)
    exact hmove D (closedHull_closed E) (le_of_lt (trdeg_of_lt_kappa hK hDlt ▸ hK))
  let seq : ∀ n : ℕ, Fin n → K := Nat.rec Fin.elim0 (fun n prev =>
    Fin.snoc prev (step n prev).choose)
  have seq_spec (n : ℕ) :
      AlgebraicIndependent
        (closedHull ((IntermediateField.adjoin X
          (range (seq n) ∪ range (τ ∘ seq n))).restrictScalars k))
        ![seq (n + 1) (Fin.last n), τ (seq (n + 1) (Fin.last n))] := by
    simpa [seq, Fin.snoc_last] using (step n (seq n)).choose_spec
  have seq_cast (n : ℕ) (i : Fin n) : seq (n + 1) i.castSucc = seq n i := by
    simp [seq, Fin.snoc_castSucc]
  have seq_compat : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin m),
      seq n ⟨i.1, lt_of_lt_of_le i.2 h⟩ = seq m i := by
    intro m n h
    induction h with
    | refl => intro i; rfl
    | step h ih =>
      intro i
      exact (seq_cast _ ⟨i.1, lt_of_lt_of_le i.2 h⟩).trans (ih i)
  let a0 : ℕ → K := fun n => seq (n + 1) (Fin.last n)
  have a0_eq (n : ℕ) (i : Fin n) : a0 i.1 = seq n i := by
    change seq (i.1 + 1) (Fin.last i.1) = seq n i
    exact (seq_compat i.2 (Fin.last i.1)).symm
  have hind_fin : ∀ n : ℕ,
      AlgebraicIndependent X (Sum.elim (seq n) (τ ∘ seq n)) := by
    intro n
    induction n with
    | zero =>
      have : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
      exact algebraicIndependent_empty_type
    | succ n ih =>
      let prev_f : Fin n ⊕ Fin n → K := Sum.elim (seq n) (τ ∘ seq n)
      let cur_f : Fin (n + 1) ⊕ Fin (n + 1) → K := Sum.elim (seq (n + 1)) (τ ∘ seq (n + 1))
      let sub : Set (Fin (n + 1) ⊕ Fin (n + 1)) :=
        { z | match z with | Sum.inl i => i.1 < n | Sum.inr i => i.1 < n }
      rw [AlgebraicIndependent.iff_adjoin_image (R := X) (x := cur_f) sub]
      constructor
      · let e : sub ≃ Fin n ⊕ Fin n :=
          { toFun := fun ⟨z, hz⟩ => match z, hz with
              | Sum.inl i, hi => Sum.inl ⟨i.1, hi⟩
              | Sum.inr i, hi => Sum.inr ⟨i.1, hi⟩
            invFun := fun z => match z with
              | Sum.inl i => ⟨Sum.inl i.castSucc, i.2⟩
              | Sum.inr i => ⟨Sum.inr i.castSucc, i.2⟩
            left_inv := fun ⟨z, hz⟩ => by cases z <;> rfl
            right_inv := fun z => by cases z <;> rfl }
        have hcomp : (fun x : sub => cur_f x) = prev_f ∘ e := by
          funext ⟨z, hz⟩
          cases z with
          | inl i =>
            exact (congrArg (seq (n + 1)) (Fin.ext rfl : i = (⟨i.1, hz⟩ : Fin n).castSucc)).trans
              (seq_cast n ⟨i.1, hz⟩)
          | inr i =>
            exact congrArg τ ((congrArg (seq (n + 1))
              (Fin.ext rfl : i = (⟨i.1, hz⟩ : Fin n).castSucc)).trans (seq_cast n ⟨i.1, hz⟩))
        rw [hcomp]
        exact ih.comp e e.injective
      · have himg : cur_f '' sub = range (seq n) ∪ range (τ ∘ seq n) := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩
            cases z with
            | inl i =>
              left
              refine ⟨⟨i.1, hz⟩, ?_⟩
              exact ((congrArg (seq (n + 1))
                (Fin.ext rfl : i = (⟨i.1, hz⟩ : Fin n).castSucc)).trans (seq_cast n ⟨i.1, hz⟩)).symm
            | inr i =>
              right
              refine ⟨⟨i.1, hz⟩, ?_⟩
              exact congrArg τ ((congrArg (seq (n + 1))
                (Fin.ext rfl : i = (⟨i.1, hz⟩ : Fin n).castSucc)).trans (seq_cast n ⟨i.1, hz⟩)).symm
          · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
            · exact ⟨Sum.inl i.castSucc, i.2, seq_cast n i⟩
            · exact ⟨Sum.inr i.castSucc, i.2, congrArg τ (seq_cast n i)⟩
        rw [himg]
        let E : IF (k := k) (K := K) :=
          (IntermediateField.adjoin X (range (seq n) ∪ range (τ ∘ seq n))).restrictScalars k
        let D := closedHull E
        have hED : E ≤ D := le_closedHull E
        let : Algebra E D := (IntermediateField.inclusion hED).toRingHom.toAlgebra
        let : IsScalarTower E D K := IsScalarTower.of_algebraMap_eq' rfl
        have hpair : AlgebraicIndependent E ![seq (n + 1) (Fin.last n), τ (seq (n + 1) (Fin.last n))] :=
          (seq_spec n).restrictScalars (IntermediateField.inclusion hED).injective
        have eq_last_of_not_lt {i : Fin (n + 1)} (hi : ¬ i.1 < n) : i = Fin.last n :=
          Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
        let e2 : (subᶜ : Set (Fin (n + 1) ⊕ Fin (n + 1))) ≃ Fin 2 :=
          { toFun := fun ⟨z, _⟩ => match z with | Sum.inl _ => 0 | Sum.inr _ => 1
            invFun := fun i => if i = 0 then ⟨Sum.inl (Fin.last n), by simp [sub]⟩
              else ⟨Sum.inr (Fin.last n), by simp [sub]⟩
            left_inv := fun ⟨z, hz⟩ => by
              cases z with
              | inl i =>
                have hi : i = Fin.last n := eq_last_of_not_lt hz
                subst hi; rfl
              | inr i =>
                have hi : i = Fin.last n := eq_last_of_not_lt hz
                subst hi; rfl
            right_inv := fun i => by fin_cases i <;> rfl }
        have hpair' : AlgebraicIndependent E
            (fun x : (subᶜ : Set (Fin (n + 1) ⊕ Fin (n + 1))) => cur_f x) := by
          have heq : (fun x : (subᶜ : Set (Fin (n + 1) ⊕ Fin (n + 1))) => cur_f x) =
              ![seq (n + 1) (Fin.last n), τ (seq (n + 1) (Fin.last n))] ∘ e2 := by
            funext ⟨z, hz⟩
            cases z with
            | inl i =>
              have hi : i = Fin.last n := eq_last_of_not_lt hz
              subst hi; rfl
            | inr i =>
              have hi : i = Fin.last n := eq_last_of_not_lt hz
              subst hi; rfl
          rw [heq]
          exact hpair.comp e2 e2.injective
        exact IntermediateField.algebraicIndependent_adjoin_iff.mp hpair'
  have hind : AlgebraicIndependent X (Sum.elim a0 (τ ∘ a0)) := by
    rw [AlgebraicIndependent]
    intro p q hpq
    by_contra hne
    let d := p - q
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
    have hdeval : MvPolynomial.aeval (Sum.elim a0 (τ ∘ a0)) d = 0 := by simp [d, hpq]
    let deg : ℕ ⊕ ℕ → ℕ := fun z => match z with | Sum.inl m => m + 1 | Sum.inr m => m + 1
    let N : ℕ := d.vars.sup deg
    let incl : Fin N ⊕ Fin N → ℕ ⊕ ℕ := fun z =>
      match z with | Sum.inl i => Sum.inl i.1 | Sum.inr i => Sum.inr i.1
    have hincl_inj : Function.Injective incl := by
      intro x y hxy
      cases x <;> cases y <;> simp [incl] at hxy
      · exact congrArg Sum.inl (Fin.ext hxy)
      · exact congrArg Sum.inr (Fin.ext hxy)
    have hvars : ∀ v ∈ d.vars, v ∈ Set.range incl := by
      intro v hv
      have hlt : deg v ≤ N := Finset.le_sup (f := deg) hv
      cases v with
      | inl m => exact ⟨Sum.inl ⟨m, hlt⟩, rfl⟩
      | inr m => exact ⟨Sum.inr ⟨m, hlt⟩, rfl⟩
    obtain ⟨d', hd'⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range d incl hincl_inj hvars
    have hd'0 : d' ≠ 0 := fun h => hd0 (by rw [← hd', h, map_zero])
    have hcomp : Sum.elim a0 (τ ∘ a0) ∘ incl = Sum.elim (seq N) (τ ∘ seq N) := by
      funext z
      cases z with
      | inl i => exact a0_eq N i
      | inr i => exact congrArg τ (a0_eq N i)
    have hd'eval : MvPolynomial.aeval (Sum.elim (seq N) (τ ∘ seq N)) d' = 0 := by
      rw [← hcomp, ← MvPolynomial.aeval_rename, hd', hdeval]
    exact hd'0 (hind_fin N (hd'eval.trans (map_zero _).symm))
  have ha0_ind : AlgebraicIndependent X a0 :=
    hind.comp Sum.inl Sum.inl_injective
  let E₁ : IF (k := k) (K := K) := (IntermediateField.adjoin X (range a0)).restrictScalars k
  let Y₁ := closedHull E₁
  have h1 : X ≤ Y₁ := le_trans (adjoin_restrict_le X (range a0)) (le_closedHull E₁)
  have h2 : X ≤ Y₁.map τ.toAlgHom := by
    rw [← hinv]
    exact IntermediateField.map_mono τ.toAlgHom h1
  let a : ℕ → Y₁ := fun n => ⟨a0 n, le_closedHull E₁ (IntermediateField.subset_adjoin X (range a0) ⟨n, rfl⟩)⟩
  have ha_tb : letI := (IntermediateField.inclusion h1).toRingHom.toAlgebra; IsTranscendenceBasis X a :=
    basis_of_hull_over ha0_ind
  have hY₂_eq : Y₁.map τ.toAlgHom = closedHull ((IntermediateField.adjoin X (range (τ ∘ a0))).restrictScalars k) := by
    dsimp only [Y₁, E₁]
    rw [map_hull]
    congr 1
    rw [adjoin_restrict_eq_sup, adjoin_restrict_eq_sup, IntermediateField.map_sup, hinv,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hτa0_ind : AlgebraicIndependent X (τ ∘ a0) :=
    hind.comp Sum.inr Sum.inr_injective
  have hb_tb : letI := (IntermediateField.inclusion h2).toRingHom.toAlgebra;
      IsTranscendenceBasis X (fun n => (⟨τ (a n), ⟨a n, (a n).2, rfl⟩⟩ : Y₁.map τ.toAlgHom)) := by
    let : Algebra X (Y₁.map τ.toAlgHom) := (IntermediateField.inclusion h2).toRingHom.toAlgebra
    let E₂ := (IntermediateField.adjoin X (range (τ ∘ a0))).restrictScalars k
    have h2' : X ≤ closedHull E₂ := by rw [← hY₂_eq]; exact h2
    let : Algebra X (closedHull E₂) := (IntermediateField.inclusion h2').toRingHom.toAlgebra
    have htb' := basis_of_hull_over hτa0_ind
    let eqv : closedHull E₂ ≃ₐ[X] Y₁.map τ.toAlgHom :=
      { toFun := fun z => ⟨z.1, hY₂_eq.symm ▸ z.2⟩
        invFun := fun z => ⟨z.1, hY₂_eq ▸ z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hres : IsTranscendenceBasis X (eqv ∘ fun n => (⟨τ (a0 n), le_closedHull E₂
        (IntermediateField.subset_adjoin X (range (τ ∘ a0)) (mem_range_self n))⟩ : closedHull E₂)) := by
      apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      constructor
      · exact (algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl X)
          eqv.toRingHom eqv.injective (by ext x; rfl)).mpr htb'.1
      · have halg := htb'.isAlgebraic
        let J1 := Algebra.adjoin X (range fun n => (⟨τ (a0 n), le_closedHull E₂
          (IntermediateField.subset_adjoin X (range (τ ∘ a0)) (mem_range_self n))⟩ : closedHull E₂))
        let J2 := Algebra.adjoin X (range (eqv ∘ fun n => (⟨τ (a0 n), le_closedHull E₂
          (IntermediateField.subset_adjoin X (range (τ ∘ a0)) (mem_range_self n))⟩ : closedHull E₂)))
        have hmap : J1.map eqv.toAlgHom = J2 := by
          rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
        let eJ : J1 ≃+* J2 := (eqv.subalgebraMap J1).trans (Subalgebra.equivOfEq _ _ hmap) |>.toRingEquiv
        refine ⟨fun y => ?_⟩
        have h := (halg.isAlgebraic (eqv.symm y)).ringHom_of_comp_eq eJ.toRingHom eqv.toRingHom
          eJ.injective rfl
        simpa using h
    exact hres
  have htr1 : relTrdeg h1 = ℵ₀ := by
    let : Algebra X Y₁ := (IntermediateField.inclusion h1).toRingHom.toAlgebra
    rw [show relTrdeg h1 = Algebra.trdeg X Y₁ from rfl, ← ha_tb.cardinalMk_eq_trdeg]
    simp
  have htr2 : relTrdeg h2 = ℵ₀ := by
    let : Algebra X (Y₁.map τ.toAlgHom) := (IntermediateField.inclusion h2).toRingHom.toAlgebra
    rw [show relTrdeg h2 = Algebra.trdeg X (Y₁.map τ.toAlgHom) from rfl, ← hb_tb.cardinalMk_eq_trdeg]
    simp
  refine ⟨Y₁, h1, h2, a, closedHull_closed E₁, ?_, htr1, htr2, ha_tb, hb_tb, hind⟩
  rw [hY₂_eq]
  exact closedHull_closed _

end
end FieldFoundation



section MainProof
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem algEquiv_inv_apply {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    (f : A ≃ₐ[R] A) (x : A) : f⁻¹ x = f.symm x := rfl

private theorem relTrdeg_congr {A A' B : IF (k := k) (K := K)} (hA : A = A')
    (h : A ≤ B) (h' : A' ≤ B) : relTrdeg h = relTrdeg h' := by
  subst hA; rfl

private theorem transportAut {A B : IF (k := k) (K := K)} (h : A = B) (f : B ≃ₐ[k] B) :
    ∃ g : A ≃ₐ[k] A, ∀ x : A, (g x : K) = f ⟨x, h.le x.2⟩ := by
  subst h
  exact ⟨f, fun _ => rfl⟩

private theorem transportAutTop {A : IF (k := k) (K := K)} (h : A = ⊤) (f : A ≃ₐ[k] A) :
    ∃ g : K ≃ₐ[k] K, ∀ x : A, g x = f x := by
  subst h
  exact ⟨(IntermediateField.topEquiv.symm.trans f).trans IntermediateField.topEquiv, fun _ => rfl⟩

private def restrictAut (s : K ≃ₐ[k] K) {X : IF (k := k) (K := K)}
    (hX : X.map s.toAlgHom = X) : X ≃ₐ[k] X :=
  { toFun := fun x => ⟨s x.1, hX.le ⟨x.1, x.2, rfl⟩⟩
    invFun := fun x => ⟨s.symm x.1, (mem_shift s X x.1).mp (hX.symm.le x.2)⟩
    left_inv := fun x => Subtype.ext (s.symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext (s.apply_symm_apply x.1)
    map_mul' := fun x y => Subtype.ext (s.map_mul x.1 y.1)
    map_add' := fun x y => Subtype.ext (s.map_add x.1 y.1)
    commutes' := fun r => Subtype.ext (s.commutes r) }

private theorem restrictAut_apply (s : K ≃ₐ[k] K) {X : IF (k := k) (K := K)}
    (hX : X.map s.toAlgHom = X) (x : X) :
    (restrictAut s hX x : K) = s x := rfl

private theorem restrictAut_symm_apply (s : K ≃ₐ[k] K) {X : IF (k := k) (K := K)}
    (hX : X.map s.toAlgHom = X) (x : X) :
    ((restrictAut s hX).symm x : K) = s.symm x := by
  apply s.injective
  rw [s.apply_symm_apply]
  change (restrictAut s hX ((restrictAut s hX).symm x) : K) = x
  rw [AlgEquiv.apply_symm_apply]

private theorem map_eq_of_extends {X : IF (k := k) (K := K)}
    {f : X ≃ₐ[k] X} {g : K ≃ₐ[k] K} (hg : ∀ x : X, g x = f x) :
    X.map g.toAlgHom = X := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change g (⟨x, hx⟩ : X) ∈ X
    rw [hg ⟨x, hx⟩]
    exact (f ⟨x, hx⟩).2
  · intro hy
    refine ⟨(f.symm ⟨y, hy⟩ : K), (f.symm ⟨y, hy⟩).2, ?_⟩
    change g (f.symm ⟨y, hy⟩) = y
    rw [hg (f.symm ⟨y, hy⟩)]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hy⟩)

private theorem ext_symm_sub {X Y : IF (k := k) (K := K)} (h : X ≤ Y)
    (fX : X ≃ₐ[k] X) (fY : Y ≃ₐ[k] Y)
    (hext : ∀ x : X, (fY ⟨x, h x.2⟩ : K) = fX x) (x : X) :
    (fY.symm ⟨x, h x.2⟩ : K) = fX.symm x := by
  have h1 : fY ⟨fX.symm x, h (fX.symm x).2⟩ = ⟨x, h x.2⟩ := by
    apply Subtype.ext
    rw [hext (fX.symm x)]
    exact congrArg Subtype.val (fX.apply_symm_apply x)
  have h2 := congrArg (fun z : Y => (fY.symm z : K)) h1
  simpa using h2.symm

private theorem ext_symm_glob {X : IF (k := k) (K := K)}
    (fX : X ≃ₐ[k] X) (g : K ≃ₐ[k] K)
    (hext : ∀ x : X, g x = fX x) (x : X) :
    g.symm x = fX.symm x := by
  apply g.injective
  rw [g.apply_symm_apply, hext (fX.symm x)]
  exact congrArg Subtype.val (fX.apply_symm_apply x).symm

private def Psi {G : Type} [Group G] (τ f u : G) : G :=
  f * τ * u * τ⁻¹ * u⁻¹ * f⁻¹

private theorem Psi_mem_normalClosure (τ f u : K ≃ₐ[k] K) :
    Psi τ f u ∈ Subgroup.normalClosure ({τ} : Set (K ≃ₐ[k] K)) := by
  let N := Subgroup.normalClosure ({τ} : Set (K ≃ₐ[k] K))
  have hτ : τ ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton τ)
  have h1 : f * τ * f⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance τ hτ f
  have h2 : (f * u) * τ⁻¹ * (f * u)⁻¹ ∈ N :=
    Subgroup.Normal.conj_mem inferInstance τ⁻¹ (N.inv_mem hτ) (f * u)
  have heq : Psi τ f u = (f * τ * f⁻¹) * ((f * u) * τ⁻¹ * (f * u)⁻¹) := by
    simp only [Psi]
    group
  rw [heq]
  exact N.mul_mem h1 h2

private theorem Psi_ext_sub {X Y : IF (k := k) (K := K)} (h : X ≤ Y)
    {τX fX uX : X ≃ₐ[k] X} {τY fY uY : Y ≃ₐ[k] Y}
    (hτ : ∀ x : X, (τY ⟨x, h x.2⟩ : K) = τX x)
    (hf : ∀ x : X, (fY ⟨x, h x.2⟩ : K) = fX x)
    (hu : ∀ x : X, (uY ⟨x, h x.2⟩ : K) = uX x) (x : X) :
    (Psi τY fY uY ⟨x, h x.2⟩ : K) = Psi τX fX uX x := by
  have hf' (z : X) : (fY.symm ⟨z, h z.2⟩ : K) = fX.symm z := ext_symm_sub h fX fY hf z
  have hu' (z : X) : (uY.symm ⟨z, h z.2⟩ : K) = uX.symm z := ext_symm_sub h uX uY hu z
  have hτ' (z : X) : (τY.symm ⟨z, h z.2⟩ : K) = τX.symm z := ext_symm_sub h τX τY hτ z
  have lift_eq {z : Y} {w : X} (hz : (z : K) = w) : z = ⟨w, h w.2⟩ := Subtype.ext hz
  simp only [Psi, AlgEquiv.mul_apply, algEquiv_inv_apply]
  let x1 := fX.symm x
  let x2 := uX.symm x1
  let x3 := τX.symm x2
  let x4 := uX x3
  let x5 := τX x4
  have s1 : fY.symm ⟨x, h x.2⟩ = ⟨x1, h x1.2⟩ := lift_eq (hf' x)
  rw [s1]
  have s2 : uY.symm ⟨x1, h x1.2⟩ = ⟨x2, h x2.2⟩ := lift_eq (hu' x1)
  rw [s2]
  have s3 : τY.symm ⟨x2, h x2.2⟩ = ⟨x3, h x3.2⟩ := lift_eq (hτ' x2)
  rw [s3]
  have s4 : uY ⟨x3, h x3.2⟩ = ⟨x4, h x4.2⟩ := lift_eq (hu x3)
  rw [s4]
  have s5 : τY ⟨x4, h x4.2⟩ = ⟨x5, h x5.2⟩ := lift_eq (hτ x4)
  rw [s5]
  exact hf x5

private theorem Psi_ext_glob {X : IF (k := k) (K := K)}
    {τX fX uX : X ≃ₐ[k] X} {τ f u : K ≃ₐ[k] K}
    (hτ : ∀ x : X, τ x = τX x)
    (hf : ∀ x : X, f x = fX x)
    (hu : ∀ x : X, u x = uX x) (x : X) :
    Psi τ f u x = Psi τX fX uX x := by
  have hf' (z : X) : f.symm z = fX.symm z := ext_symm_glob fX f hf z
  have hu' (z : X) : u.symm z = uX.symm z := ext_symm_glob uX u hu z
  have hτ' (z : X) : τ.symm z = τX.symm z := ext_symm_glob τX τ hτ z
  simp only [Psi, AlgEquiv.mul_apply, algEquiv_inv_apply]
  rw [hf' x, hu' _, hτ' _, hu _, hτ _, hf _]

private theorem central [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    (τ : K ≃ₐ[k] K)
    (hmove : ∀ D : IF (k := k) (K := K), IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, τ a])
    {X Y : IF (k := k) (K := K)} (hXY : X ≤ Y)
    (hXc : IsAlgClosed X) (hYc : IsAlgClosed Y)
    (hXlt : Algebra.trdeg k X < Algebra.trdeg k K)
    (hYtr : relTrdeg hXY = ℵ₀)
    (hXτ : X.map τ.toAlgHom = X)
    (f u : X ≃ₐ[k] X) (h : Y ≃ₐ[k] Y)
    (hh : ∀ x : X, (h ⟨x, hXY x.2⟩ : K) = Psi (restrictAut τ hXτ) f u x) :
    ∃ f' u' : K ≃ₐ[k] K,
      (∀ x : X, f' x = f x) ∧ (∀ x : X, u' x = u x) ∧
      (∀ y : Y, Psi τ f' u' y = h y) := by
  obtain ⟨Y₁, h1, h2, a, hY₁c, hY₂c, htr1, htr2, ha_tb, hb_tb, hind⟩ :=
    imageInd hK τ hmove hXlt hXτ
  let Y₂ := Y₁.map τ.toAlgHom
  obtain ⟨f', hf'X, hf'map⟩ := iso_accept hK h2 hXY hY₂c hYc hXlt htr2 hYtr f
  let f₂ : Y₂ ≃ₐ[k] Y := (Y₂.equivMap f'.toAlgHom).trans (IntermediateField.equivOfEq hf'map)
  have hf₂_symm_apply (y : Y) : (f₂.symm y : K) = f'.symm y := by
    apply f'.injective
    rw [f'.apply_symm_apply]
    change (f₂ (f₂.symm y) : K) = y
    rw [AlgEquiv.apply_symm_apply]
  let h₂ : Y₂ ≃ₐ[k] Y₂ := (f₂.trans h).trans f₂.symm
  have hh₂_apply (y : Y₂) : (h₂ y : K) = f'.symm (h (f₂ y)) := hf₂_symm_apply (h (f₂ y))
  let τX : X ≃ₐ[k] X := restrictAut τ hXτ
  have hh₂_X (x : X) : (h₂ ⟨x, h2 x.2⟩ : K) = (τX * u * τX⁻¹ * u⁻¹) x := by
    have hfx : f₂ ⟨x, h2 x.2⟩ = ⟨f x, hXY (f x).2⟩ := Subtype.ext (hf'X x)
    rw [hh₂_apply, hfx, hh (f x)]
    have hpsi : (Psi τX f u (f x) : K) = f ((τX * u * τX⁻¹ * u⁻¹) x) := by
      simp only [Psi, AlgEquiv.mul_apply, algEquiv_inv_apply, AlgEquiv.symm_apply_apply]
    rw [hpsi, ← hf'X ((τX * u * τX⁻¹ * u⁻¹) x), f'.symm_apply_apply]
  obtain ⟨u₂g, hu₂X, hu₂map⟩ := iso_accept hK h2 h2 hY₂c hY₂c hXlt htr2 htr2 u
  let u₂ : Y₂ ≃ₐ[k] Y₂ := (Y₂.equivMap u₂g.toAlgHom).trans (IntermediateField.equivOfEq hu₂map)
  let τ₁₂ : Y₁ ≃ₐ[k] Y₂ := Y₁.equivMap τ.toAlgHom
  have hτ₁₂_symm_apply (y : Y₂) : (τ₁₂.symm y : K) = τ.symm y := by
    apply τ.injective
    rw [τ.apply_symm_apply]
    change (τ₁₂ (τ₁₂.symm y) : K) = y
    rw [AlgEquiv.apply_symm_apply]
  let u₁ : Y₁ ≃ₐ[k] Y₁ := ((τ₁₂.trans u₂).trans h₂).trans τ₁₂.symm
  have hu₁_X (x : X) : (u₁ ⟨x, h1 x.2⟩ : K) = u x := by
    have s1 : τ₁₂ ⟨x, h1 x.2⟩ = ⟨τX x, h2 (τX x).2⟩ := Subtype.ext rfl
    have s2 : u₂ ⟨τX x, h2 (τX x).2⟩ = ⟨u (τX x), h2 (u (τX x)).2⟩ :=
      Subtype.ext (hu₂X (τX x))
    change (τ₁₂.symm (h₂ (u₂ (τ₁₂ ⟨x, h1 x.2⟩))) : K) = u x
    rw [s1, s2, hτ₁₂_symm_apply, hh₂_X (u (τX x))]
    have hcalc : ((τX * u * τX⁻¹ * u⁻¹) (u (τX x)) : K) = τ (u x) := by
      simp only [AlgEquiv.mul_apply, algEquiv_inv_apply, AlgEquiv.symm_apply_apply]
      rfl
    rw [hcalc, τ.symm_apply_apply]
  have hY₁lt : Algebra.trdeg k Y₁ < Algebra.trdeg k K := by
    rw [← relTrdeg_add h1, htr1]
    exact card_add_lt_of_lt hK hXlt hK
  have hY₂lt : Algebra.trdeg k Y₂ < Algebra.trdeg k K := by
    rw [← relTrdeg_add h2, htr2]
    exact card_add_lt_of_lt hK hXlt hK
  let b : ℕ → Y₂ := fun n => ⟨τ (a n), ⟨a n, (a n).2, rfl⟩⟩
  obtain ⟨u', hu'1, hu'2⟩ := amalgam_global hK h1 h2 hXc hY₁lt hY₂lt a b ha_tb hb_tb hind
    u u₁ u₂ hu₁_X (fun x => hu₂X x)
  refine ⟨f', u', hf'X, fun x => (hu'1 ⟨x, h1 x.2⟩).trans (hu₁_X x), fun y => ?_⟩
  let y₂ : Y₂ := f₂.symm y
  have hy₂ : (y₂ : K) = f'.symm y := hf₂_symm_apply y
  have hu'symm : u'.symm y₂ = u₂.symm y₂ := ext_symm_glob u₂ u' hu'2 y₂
  let y₁ : Y₁ := τ₁₂.symm (u₂.symm y₂)
  have hy₁ : (y₁ : K) = τ.symm (u₂.symm y₂) := hτ₁₂_symm_apply (u₂.symm y₂)
  have hu'y₁ : u' y₁ = u₁ y₁ := hu'1 y₁
  have hτu₁ : τ (u₁ y₁ : K) = h₂ y₂ := by
    change τ (τ₁₂.symm (h₂ (u₂ (τ₁₂ y₁))) : K) = h₂ y₂
    rw [hτ₁₂_symm_apply, τ.apply_symm_apply]
    simp only [y₁, AlgEquiv.apply_symm_apply]
  simp only [Psi, AlgEquiv.mul_apply, algEquiv_inv_apply]
  rw [← hy₂, hu'symm, ← hy₁, hu'y₁, hτu₁, hh₂_apply, f'.apply_symm_apply]
  simp only [y₂, AlgEquiv.apply_symm_apply]

private theorem glue_directed {ι : Type} [Nonempty ι]
    {C : ι → IF (k := k) (K := K)} (hdir : Directed (· ≤ ·) C)
    (F : ∀ i, C i ≃ₐ[k] C i)
    (hcompat : ∀ i j (hij : C i ≤ C j) (x : C i), (F j ⟨x, hij x.2⟩ : K) = F i x) :
    ∃ G : (⨆ i, C i : IF (k := k) (K := K)) ≃ₐ[k] (⨆ i, C i : IF (k := k) (K := K)),
      ∀ i (x : C i), (G ⟨x, le_iSup C i x.2⟩ : K) = F i x := by
  classical
  let Y : IF (k := k) (K := K) := ⨆ i, C i
  have hmem (y : Y) : ∃ i, (y : K) ∈ C i := (mem_iSup_of_directed hdir).mp y.2
  have huniq : ∀ {i j : ι} {z : K} (hi : z ∈ C i) (hj : z ∈ C j),
      (F i ⟨z, hi⟩ : K) = F j ⟨z, hj⟩ := by
    intro i j z hi hj
    obtain ⟨m, him, hjm⟩ := hdir i j
    rw [← hcompat i m him ⟨z, hi⟩, ← hcompat j m hjm ⟨z, hj⟩]
  have huniq_symm : ∀ {i j : ι} {z : K} (hi : z ∈ C i) (hj : z ∈ C j),
      ((F i).symm ⟨z, hi⟩ : K) = (F j).symm ⟨z, hj⟩ := by
    intro i j z hi hj
    obtain ⟨m, him, hjm⟩ := hdir i j
    have hm1 := ext_symm_sub him (F i) (F m) (hcompat i m him) ⟨z, hi⟩
    have hm2 := ext_symm_sub hjm (F j) (F m) (hcompat j m hjm) ⟨z, hj⟩
    rw [← hm1, ← hm2]
  let toF (y : Y) : Y :=
    let i := (hmem y).choose
    ⟨F i ⟨y, (hmem y).choose_spec⟩, le_iSup C i (F i ⟨y, (hmem y).choose_spec⟩).2⟩
  let invF (y : Y) : Y :=
    let i := (hmem y).choose
    ⟨(F i).symm ⟨y, (hmem y).choose_spec⟩, le_iSup C i ((F i).symm ⟨y, (hmem y).choose_spec⟩).2⟩
  have htoF (i : ι) (z : K) (hz : z ∈ C i) (hy : z ∈ Y) :
      (toF ⟨z, hy⟩ : K) = F i ⟨z, hz⟩ :=
    huniq (hmem ⟨z, hy⟩).choose_spec hz
  have htoF' (i : ι) (y : Y) (hy : (y : K) ∈ C i) :
      (toF y : K) = F i ⟨y, hy⟩ :=
    htoF i y hy y.2
  have hinvF (i : ι) (z : K) (hz : z ∈ C i) (hy : z ∈ Y) :
      (invF ⟨z, hy⟩ : K) = (F i).symm ⟨z, hz⟩ :=
    huniq_symm (hmem ⟨z, hy⟩).choose_spec hz
  let G : Y ≃ₐ[k] Y :=
    { toFun := toF
      invFun := invF
      left_inv := fun y => by
        obtain ⟨i, hi⟩ := hmem y
        apply Subtype.ext
        rw [hinvF i _ (by rw [htoF i y hi y.2]; exact (F i ⟨y, hi⟩).2) (toF y).2]
        have heq : (⟨(toF y : K), by rw [htoF i y hi y.2]; exact (F i ⟨y, hi⟩).2⟩ : C i) =
            F i ⟨y, hi⟩ := Subtype.ext (htoF i y hi y.2)
        rw [heq, AlgEquiv.symm_apply_apply]
      right_inv := fun y => by
        obtain ⟨i, hi⟩ := hmem y
        apply Subtype.ext
        rw [htoF i _ (by rw [hinvF i y hi y.2]; exact ((F i).symm ⟨y, hi⟩).2) (invF y).2]
        have heq : (⟨(invF y : K), by rw [hinvF i y hi y.2]; exact ((F i).symm ⟨y, hi⟩).2⟩ : C i) =
            (F i).symm ⟨y, hi⟩ := Subtype.ext (hinvF i y hi y.2)
        rw [heq, AlgEquiv.apply_symm_apply]
      map_mul' := fun x y => by
        obtain ⟨i, hi⟩ := hmem x
        obtain ⟨j, hj⟩ := hmem y
        obtain ⟨m, him, hjm⟩ := hdir i j
        have hxm : (x : K) ∈ C m := him hi
        have hym : (y : K) ∈ C m := hjm hj
        apply Subtype.ext
        change (toF (x * y) : K) = (toF x : K) * (toF y : K)
        rw [htoF' m (x * y) ((C m).mul_mem hxm hym), htoF' m x hxm, htoF' m y hym]
        exact congrArg Subtype.val ((F m).map_mul ⟨x, hxm⟩ ⟨y, hym⟩)
      map_add' := fun x y => by
        obtain ⟨i, hi⟩ := hmem x
        obtain ⟨j, hj⟩ := hmem y
        obtain ⟨m, him, hjm⟩ := hdir i j
        have hxm : (x : K) ∈ C m := him hi
        have hym : (y : K) ∈ C m := hjm hj
        apply Subtype.ext
        change (toF (x + y) : K) = (toF x : K) + (toF y : K)
        rw [htoF' m (x + y) ((C m).add_mem hxm hym), htoF' m x hxm, htoF' m y hym]
        exact congrArg Subtype.val ((F m).map_add ⟨x, hxm⟩ ⟨y, hym⟩)
      commutes' := fun r => by
        obtain ⟨i⟩ := ‹Nonempty ι›
        apply Subtype.ext
        rw [htoF' i (algebraMap k Y r) ((C i).algebraMap_mem r)]
        exact congrArg Subtype.val ((F i).commutes r) }
  exact ⟨G, fun i x => htoF i x x.2 (le_iSup C i x.2)⟩

private structure CycleState (k K : Type) [Field k] [Field K] [Algebra k K]
    (τ ν : K ≃ₐ[k] K) where
  A : IntermediateField k K
  B : IntermediateField k K
  hAB : A ≤ B
  hABtr : relTrdeg hAB = ℵ₀
  hAc : IsAlgClosed A
  hBc : IsAlgClosed B
  hAlt : Algebra.trdeg k A < Algebra.trdeg k K
  hBlt : Algebra.trdeg k B < Algebra.trdeg k K
  hAτ : A.map τ.toAlgHom = A
  hAν : A.map ν.toAlgHom = A
  hBτ : B.map τ.toAlgHom = B
  hBν : B.map ν.toAlgHom = B
  f1 : A ≃ₐ[k] A
  f2 : A ≃ₐ[k] A
  f3 : B ≃ₐ[k] B
  f4 : B ≃ₐ[k] B
  g1 : K ≃ₐ[k] K
  g2 : K ≃ₐ[k] K
  hg1 : ∀ x : A, g1 x = f1 x
  hg2 : ∀ x : A, g2 x = f2 x
  hcompat : ∀ y : B, ν (Psi (restrictAut τ hBτ) f3 f4 y) = Psi τ g1 g2 y

private structure CycleLink {k K : Type} [Field k] [Field K] [Algebra k K]
    {τ ν : K ≃ₐ[k] K} (s t : CycleState k K τ ν) : Prop where
  hBA : s.B ≤ t.A
  hBAtr : relTrdeg hBA = ℵ₀
  hf1 : ∀ x : s.A, (t.f1 ⟨x, (s.hAB.trans hBA) x.2⟩ : K) = s.f1 x
  hf2 : ∀ x : s.A, (t.f2 ⟨x, (s.hAB.trans hBA) x.2⟩ : K) = s.f2 x
  hf3 : ∀ x : s.B, (t.f3 ⟨x, (hBA.trans t.hAB) x.2⟩ : K) = s.f3 x
  hf4 : ∀ x : s.B, (t.f4 ⟨x, (hBA.trans t.hAB) x.2⟩ : K) = s.f4 x
  hg1 : ∀ z : t.A, (t.f1 z : K) = s.g1 z
  hg2 : ∀ z : t.A, (t.f2 z : K) = s.g2 z

private structure CycleInit {k K : Type} [Field k] [Field K] [Algebra k K]
    {τ ν : K ≃ₐ[k] K} {X : IntermediateField k K}
    (f1 f2 f3 f4 : X ≃ₐ[k] X) (a : K) (s : CycleState k K τ ν) : Prop where
  hA : s.A = X
  ha : a ∈ s.B
  hf1 : ∀ x : X, (s.f1 ⟨x, hA.symm ▸ x.2⟩ : K) = f1 x
  hf2 : ∀ x : X, (s.f2 ⟨x, hA.symm ▸ x.2⟩ : K) = f2 x
  hf3 : ∀ x : X, (s.f3 ⟨x, s.hAB (hA.symm ▸ x.2)⟩ : K) = f3 x
  hf4 : ∀ x : X, (s.f4 ⟨x, s.hAB (hA.symm ▸ x.2)⟩ : K) = f4 x

private theorem cycle_init [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    (τ ν : K ≃ₐ[k] K)
    (hmove : ∀ D : IF (k := k) (K := K), IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, τ a])
    {X : IF (k := k) (K := K)}
    (hXc : IsAlgClosed X) (hXlt : Algebra.trdeg k X < Algebra.trdeg k K)
    (hXτ : X.map τ.toAlgHom = X) (hXν : X.map ν.toAlgHom = X)
    (f1 f2 f3 f4 : X ≃ₐ[k] X)
    (heq : ∀ x : X, ν (Psi (restrictAut τ hXτ) f3 f4 x) = Psi (restrictAut τ hXτ) f1 f2 x)
    (a : K) :
    ∃ s : CycleState k K τ ν, CycleInit f1 f2 f3 f4 a s := by
  classical
  let σ : Fin 2 → K ≃ₐ[k] K := ![τ, ν]
  have hσ : ∀ i, X.map (σ i).toAlgHom = X := fun i => by fin_cases i <;> assumption
  have hXX : relTrdeg (le_refl X) ≤ ℵ₀ := by
    rw [relTrdeg_eq_zero_of_le_closedHull (le_refl X) (le_closedHull X)]
    exact bot_le
  obtain ⟨B0, hXB0, hB0c, hB0tr, haB0, hB0inv⟩ := iteration hK (le_refl X) hXlt hXX a σ hσ
  have hB0τ : B0.map τ.toAlgHom = B0 := hB0inv 0
  have hB0ν : B0.map ν.toAlgHom = B0 := hB0inv 1
  have hB0lt : Algebra.trdeg k B0 < Algebra.trdeg k K := by
    rw [← relTrdeg_add hXB0, hB0tr]
    exact card_add_lt_of_lt hK hXlt hK
  obtain ⟨f3g, hf3X, hf3map⟩ := iso_accept hK hXB0 hXB0 hB0c hB0c hXlt hB0tr hB0tr f3
  obtain ⟨f4g, hf4X, hf4map⟩ := iso_accept hK hXB0 hXB0 hB0c hB0c hXlt hB0tr hB0tr f4
  let f30 : B0 ≃ₐ[k] B0 := restrictAut f3g hf3map
  let f40 : B0 ≃ₐ[k] B0 := restrictAut f4g hf4map
  let h0 : B0 ≃ₐ[k] B0 := (Psi (restrictAut τ hB0τ) f30 f40).trans (restrictAut ν hB0ν)
  have hh0 : ∀ x : X, (h0 ⟨x, hXB0 x.2⟩ : K) = Psi (restrictAut τ hXτ) f1 f2 x := by
    intro x
    change ν (Psi (restrictAut τ hB0τ) f30 f40 ⟨x, hXB0 x.2⟩) = _
    rw [Psi_ext_sub hXB0 (τX := restrictAut τ hXτ) (fun _ => rfl) hf3X hf4X x]
    exact heq x
  obtain ⟨g10, g20, hg10, hg20, hpsi0⟩ :=
    central hK τ hmove hXB0 hXc hB0c hXlt hB0tr hXτ f1 f2 h0 hh0
  exact ⟨⟨X, B0, hXB0, hB0tr, hXc, hB0c, hXlt, hB0lt, hXτ, hXν, hB0τ, hB0ν,
    f1, f2, f30, f40, g10, g20, hg10, hg20, fun y => (hpsi0 y).symm⟩,
    ⟨rfl, haB0, fun _ => rfl, fun _ => rfl, hf3X, hf4X⟩⟩

private theorem cycle_advance [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    (τ ν : K ≃ₐ[k] K)
    (hmove : ∀ D : IF (k := k) (K := K), IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, τ a])
    (s : CycleState k K τ ν) :
    ∃ t : CycleState k K τ ν, CycleLink s t := by
  classical
  let σ1 : Fin 4 → K ≃ₐ[k] K := ![τ, ν, s.g1, s.g2]
  have hσ1 : ∀ i, s.A.map (σ1 i).toAlgHom = s.A := by
    intro i
    fin_cases i
    · exact s.hAτ
    · exact s.hAν
    · exact map_eq_of_extends s.hg1
    · exact map_eq_of_extends s.hg2
  obtain ⟨A', hBA, hA'c, hBAtr, _, hA'inv⟩ :=
    iteration hK s.hAB s.hBlt s.hABtr.le 0 σ1 hσ1
  have hA'τ : A'.map τ.toAlgHom = A' := hA'inv 0
  have hA'ν : A'.map ν.toAlgHom = A' := hA'inv 1
  have hA'g1 : A'.map s.g1.toAlgHom = A' := hA'inv 2
  have hA'g2 : A'.map s.g2.toAlgHom = A' := hA'inv 3
  have hA'lt : Algebra.trdeg k A' < Algebra.trdeg k K := by
    rw [← relTrdeg_add hBA, hBAtr]
    exact card_add_lt_of_lt hK s.hBlt hK
  let f1' : A' ≃ₐ[k] A' := restrictAut s.g1 hA'g1
  let f2' : A' ≃ₐ[k] A' := restrictAut s.g2 hA'g2
  let h' : A' ≃ₐ[k] A' := (Psi (restrictAut τ hA'τ) f1' f2').trans (restrictAut ν hA'ν).symm
  have hh' : ∀ y : s.B, (h' ⟨y, hBA y.2⟩ : K) = Psi (restrictAut τ s.hBτ) s.f3 s.f4 y := by
    intro y
    change ((restrictAut ν hA'ν).symm (Psi (restrictAut τ hA'τ) f1' f2' ⟨y, hBA y.2⟩) : K) = _
    rw [restrictAut_symm_apply]
    have hpsi : (Psi (restrictAut τ hA'τ) f1' f2' ⟨y, hBA y.2⟩ : K) = Psi τ s.g1 s.g2 y :=
      (Psi_ext_glob (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (⟨y, hBA y.2⟩ : A')).symm
    rw [hpsi, ← s.hcompat y, ν.symm_apply_apply]
  obtain ⟨g3, g4, hg3, hg4, hpsi'⟩ :=
    central hK τ hmove hBA s.hBc hA'c s.hBlt hBAtr s.hBτ s.f3 s.f4 h' hh'
  let σ2 : Fin 4 → K ≃ₐ[k] K := ![τ, ν, g3, g4]
  have hσ2 : ∀ i, s.B.map (σ2 i).toAlgHom = s.B := by
    intro i
    fin_cases i
    · exact s.hBτ
    · exact s.hBν
    · exact map_eq_of_extends hg3
    · exact map_eq_of_extends hg4
  obtain ⟨B', hA'B', hB'c, hA'B'tr, _, hB'inv⟩ :=
    iteration hK hBA hA'lt hBAtr.le 0 σ2 hσ2
  have hB'τ : B'.map τ.toAlgHom = B' := hB'inv 0
  have hB'ν : B'.map ν.toAlgHom = B' := hB'inv 1
  have hB'g3 : B'.map g3.toAlgHom = B' := hB'inv 2
  have hB'g4 : B'.map g4.toAlgHom = B' := hB'inv 3
  have hB'lt : Algebra.trdeg k B' < Algebra.trdeg k K := by
    rw [← relTrdeg_add hA'B', hA'B'tr]
    exact card_add_lt_of_lt hK hA'lt hK
  let f3' : B' ≃ₐ[k] B' := restrictAut g3 hB'g3
  let f4' : B' ≃ₐ[k] B' := restrictAut g4 hB'g4
  let h'' : B' ≃ₐ[k] B' := (Psi (restrictAut τ hB'τ) f3' f4').trans (restrictAut ν hB'ν)
  have hh'' : ∀ y : A', (h'' ⟨y, hA'B' y.2⟩ : K) = Psi (restrictAut τ hA'τ) f1' f2' y := by
    intro y
    change ν (Psi (restrictAut τ hB'τ) f3' f4' ⟨y, hA'B' y.2⟩ : K) = _
    have hpsi : (Psi (restrictAut τ hB'τ) f3' f4' ⟨y, hA'B' y.2⟩ : K) = Psi τ g3 g4 y :=
      (Psi_ext_glob (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (⟨y, hA'B' y.2⟩ : B')).symm
    rw [hpsi, hpsi' y]
    change ν ((restrictAut ν hA'ν).symm (Psi (restrictAut τ hA'τ) f1' f2' y) : K) = _
    rw [restrictAut_symm_apply, ν.apply_symm_apply]
  obtain ⟨g1', g2', hg1', hg2', hpsi''⟩ :=
    central hK τ hmove hA'B' hA'c hB'c hA'lt hA'B'tr hA'τ f1' f2' h'' hh''
  exact ⟨⟨A', B', hA'B', hA'B'tr, hA'c, hB'c, hA'lt, hB'lt, hA'τ, hA'ν, hB'τ, hB'ν,
    f1', f2', f3', f4', g1', g2', hg1', hg2', fun y => (hpsi'' y).symm⟩,
    ⟨hBA, hBAtr, fun x => s.hg1 x, fun x => s.hg2 x, fun x => hg3 x, fun x => hg4 x,
    fun _ => rfl, fun _ => rfl⟩⟩

private theorem succ_step [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    (τ ν : K ≃ₐ[k] K)
    (hmove : ∀ D : IF (k := k) (K := K), IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, τ a])
    {X : IF (k := k) (K := K)}
    (hXc : IsAlgClosed X) (hXlt : Algebra.trdeg k X < Algebra.trdeg k K)
    (hXτ : X.map τ.toAlgHom = X) (hXν : X.map ν.toAlgHom = X)
    (f1 f2 f3 f4 : X ≃ₐ[k] X)
    (heq : ∀ x : X, ν (Psi (restrictAut τ hXτ) f3 f4 x) = Psi (restrictAut τ hXτ) f1 f2 x)
    (a : K) :
    ∃ (Y : IF (k := k) (K := K)) (hXY : X ≤ Y)
      (_hYc : IsAlgClosed Y) (hYτ : Y.map τ.toAlgHom = Y) (_hYν : Y.map ν.toAlgHom = Y)
      (f1' f2' f3' f4' : Y ≃ₐ[k] Y),
      relTrdeg hXY = ℵ₀ ∧ a ∈ Y ∧
      (∀ x : X, (f1' ⟨x, hXY x.2⟩ : K) = f1 x) ∧
      (∀ x : X, (f2' ⟨x, hXY x.2⟩ : K) = f2 x) ∧
      (∀ x : X, (f3' ⟨x, hXY x.2⟩ : K) = f3 x) ∧
      (∀ x : X, (f4' ⟨x, hXY x.2⟩ : K) = f4 x) ∧
      (∀ y : Y, ν (Psi (restrictAut τ hYτ) f3' f4' y) = Psi (restrictAut τ hYτ) f1' f2' y) := by
  classical
  obtain ⟨seq, hs0, hlink⟩ : ∃ seq : ℕ → CycleState k K τ ν,
      CycleInit f1 f2 f3 f4 a (seq 0) ∧ ∀ n, CycleLink (seq n) (seq (n + 1)) := by
    let s0 := (cycle_init hK τ ν hmove hXc hXlt hXτ hXν f1 f2 f3 f4 heq a).choose
    refine ⟨Nat.rec s0 (fun _ s => (cycle_advance hK τ ν hmove s).choose),
      (cycle_init hK τ ν hmove hXc hXlt hXτ hXν f1 f2 f3 f4 heq a).choose_spec,
      fun n => (cycle_advance hK τ ν hmove _).choose_spec⟩
  have h0A : (seq 0).A = X := hs0.hA
  have ha0 : a ∈ (seq 0).B := hs0.ha
  have h0f1 : ∀ x : X, ((seq 0).f1 ⟨x, h0A.symm ▸ x.2⟩ : K) = f1 x := hs0.hf1
  have h0f2 : ∀ x : X, ((seq 0).f2 ⟨x, h0A.symm ▸ x.2⟩ : K) = f2 x := hs0.hf2
  have h0f3 : ∀ x : X, ((seq 0).f3 ⟨x, (seq 0).hAB (h0A.symm ▸ x.2)⟩ : K) = f3 x := hs0.hf3
  have h0f4 : ∀ x : X, ((seq 0).f4 ⟨x, (seq 0).hAB (h0A.symm ▸ x.2)⟩ : K) = f4 x := hs0.hf4
  have hstep_le (n : ℕ) : (seq n).B ≤ (seq (n + 1)).A := (hlink n).hBA
  have hstep_tr (n : ℕ) : relTrdeg (hstep_le n) = ℵ₀ := (hlink n).hBAtr
  have hstep_f1 (n : ℕ) (x : (seq n).A) :
      ((seq (n + 1)).f1 ⟨x, ((seq n).hAB.trans (hstep_le n)) x.2⟩ : K) = (seq n).f1 x :=
    (hlink n).hf1 x
  have hstep_f2 (n : ℕ) (x : (seq n).A) :
      ((seq (n + 1)).f2 ⟨x, ((seq n).hAB.trans (hstep_le n)) x.2⟩ : K) = (seq n).f2 x :=
    (hlink n).hf2 x
  have hstep_f3 (n : ℕ) (x : (seq n).B) :
      ((seq (n + 1)).f3 ⟨x, ((hstep_le n).trans (seq (n + 1)).hAB) x.2⟩ : K) = (seq n).f3 x :=
    (hlink n).hf3 x
  have hstep_f4 (n : ℕ) (x : (seq n).B) :
      ((seq (n + 1)).f4 ⟨x, ((hstep_le n).trans (seq (n + 1)).hAB) x.2⟩ : K) = (seq n).f4 x :=
    (hlink n).hf4 x
  have hstep_g1 (n : ℕ) (z : (seq (n + 1)).A) :
      ((seq (n + 1)).f1 z : K) = (seq n).g1 z :=
    (hlink n).hg1 z
  have hstep_g2 (n : ℕ) (z : (seq (n + 1)).A) :
      ((seq (n + 1)).f2 z : K) = (seq n).g2 z :=
    (hlink n).hg2 z
  have hA_mono : Monotone (fun n => (seq n).A) :=
    monotone_nat_of_le_succ fun n => (seq n).hAB.trans (hstep_le n)
  have hB_mono : Monotone (fun n => (seq n).B) :=
    monotone_nat_of_le_succ fun n => (hstep_le n).trans (seq (n + 1)).hAB
  have hA_dir : Directed (· ≤ ·) (fun n => (seq n).A) := hA_mono.directed_le
  have hB_dir : Directed (· ≤ ·) (fun n => (seq n).B) := hB_mono.directed_le
  let Y : IF (k := k) (K := K) := ⨆ n, (seq n).A
  have hY_eq_B : Y = ⨆ n, (seq n).B := by
    apply le_antisymm
    · exact iSup_le fun n => (seq n).hAB.trans (le_iSup (fun m => (seq m).B) n)
    · exact iSup_le fun n => (hstep_le n).trans (le_iSup (fun m => (seq m).A) (n + 1))
  have hXY : X ≤ Y := by
    rw [← h0A]
    exact le_iSup (fun m => (seq m).A) 0
  have hYc : IsAlgClosed Y := isAlgClosed_iSup_of_directed hA_dir (fun n => (seq n).hAc)
  have hYτ : Y.map τ.toAlgHom = Y := map_iSup_eq_of_inv hA_dir τ (fun n => (seq n).hAτ)
  have hYν : Y.map ν.toAlgHom = Y := map_iSup_eq_of_inv hA_dir ν (fun n => (seq n).hAν)
  have hA_compat_f1 : ∀ m n (hmn : m ≤ n) (x : (seq m).A),
      ((seq n).f1 ⟨x, hA_mono hmn x.2⟩ : K) = (seq m).f1 x := by
    intro m n hmn
    induction hmn with
    | refl => intro x; rfl
    | step h ih =>
      intro x
      exact (hstep_f1 _ ⟨x, hA_mono h x.2⟩).trans (ih x)
  have hA_compat_f2 : ∀ m n (hmn : m ≤ n) (x : (seq m).A),
      ((seq n).f2 ⟨x, hA_mono hmn x.2⟩ : K) = (seq m).f2 x := by
    intro m n hmn
    induction hmn with
    | refl => intro x; rfl
    | step h ih =>
      intro x
      exact (hstep_f2 _ ⟨x, hA_mono h x.2⟩).trans (ih x)
  have hB_compat_f3 : ∀ m n (hmn : m ≤ n) (x : (seq m).B),
      ((seq n).f3 ⟨x, hB_mono hmn x.2⟩ : K) = (seq m).f3 x := by
    intro m n hmn
    induction hmn with
    | refl => intro x; rfl
    | step h ih =>
      intro x
      exact (hstep_f3 _ ⟨x, hB_mono h x.2⟩).trans (ih x)
  have hB_compat_f4 : ∀ m n (hmn : m ≤ n) (x : (seq m).B),
      ((seq n).f4 ⟨x, hB_mono hmn x.2⟩ : K) = (seq m).f4 x := by
    intro m n hmn
    induction hmn with
    | refl => intro x; rfl
    | step h ih =>
      intro x
      exact (hstep_f4 _ ⟨x, hB_mono h x.2⟩).trans (ih x)
  have compat_le_A {F : ∀ n, (seq n).A ≃ₐ[k] (seq n).A}
      (hc : ∀ m n (hmn : m ≤ n) (x : (seq m).A), (F n ⟨x, hA_mono hmn x.2⟩ : K) = F m x) :
      ∀ i j (hij : (seq i).A ≤ (seq j).A) (x : (seq i).A), (F j ⟨x, hij x.2⟩ : K) = F i x := by
    intro i j hij x
    rcases le_total i j with h | h
    · exact hc i j h x
    · exact (hc j i h ⟨x, hij x.2⟩).symm
  have compat_le_B {F : ∀ n, (seq n).B ≃ₐ[k] (seq n).B}
      (hc : ∀ m n (hmn : m ≤ n) (x : (seq m).B), (F n ⟨x, hB_mono hmn x.2⟩ : K) = F m x) :
      ∀ i j (hij : (seq i).B ≤ (seq j).B) (x : (seq i).B), (F j ⟨x, hij x.2⟩ : K) = F i x := by
    intro i j hij x
    rcases le_total i j with h | h
    · exact hc i j h x
    · exact (hc j i h ⟨x, hij x.2⟩).symm
  obtain ⟨f1', hf1'⟩ := glue_directed hA_dir (fun n => (seq n).f1) (compat_le_A hA_compat_f1)
  obtain ⟨f2', hf2'⟩ := glue_directed hA_dir (fun n => (seq n).f2) (compat_le_A hA_compat_f2)
  obtain ⟨f3B, hf3B⟩ := glue_directed hB_dir (fun n => (seq n).f3) (compat_le_B hB_compat_f3)
  obtain ⟨f4B, hf4B⟩ := glue_directed hB_dir (fun n => (seq n).f4) (compat_le_B hB_compat_f4)
  obtain ⟨f3', hf3'⟩ := transportAut hY_eq_B f3B
  obtain ⟨f4', hf4'⟩ := transportAut hY_eq_B f4B
  have hf3'_B (n : ℕ) (x : (seq n).B) :
      (f3' ⟨x, (hstep_le n).trans (le_iSup (fun m => (seq m).A) (n + 1)) x.2⟩ : K) =
        (seq n).f3 x :=
    (hf3' ⟨x, (hstep_le n).trans (le_iSup (fun m => (seq m).A) (n + 1)) x.2⟩).trans (hf3B n x)
  have hf4'_B (n : ℕ) (x : (seq n).B) :
      (f4' ⟨x, (hstep_le n).trans (le_iSup (fun m => (seq m).A) (n + 1)) x.2⟩ : K) =
        (seq n).f4 x :=
    (hf4' ⟨x, (hstep_le n).trans (le_iSup (fun m => (seq m).A) (n + 1)) x.2⟩).trans (hf4B n x)
  have htr_n : ∀ n, relTrdeg (show X ≤ (seq n).A from h0A ▸ hA_mono (Nat.zero_le n)) ≤ ℵ₀ := by
    intro n
    induction n with
    | zero =>
      have halg : (seq 0).A ≤ closedHull X := by rw [h0A]; exact le_closedHull X
      rw [relTrdeg_eq_zero_of_le_closedHull _ halg]
      exact bot_le
    | succ n ih =>
      have h1 : X ≤ (seq n).A := h0A ▸ hA_mono (Nat.zero_le n)
      have h2 : (seq n).A ≤ (seq (n + 1)).A := (seq n).hAB.trans (hstep_le n)
      rw [← relTrdeg_trans h1 h2, ← relTrdeg_trans (seq n).hAB (hstep_le n),
        (seq n).hABtr, hstep_tr n, Cardinal.add_eq_self le_rfl]
      exact (add_le_add ih le_rfl).trans (Cardinal.add_eq_self le_rfl).le
  have hYtr_le : relTrdeg hXY ≤ ℵ₀ := by
    have hsum := relTrdeg_iSup_le (X := X) (C := fun n => (seq n).A)
      (fun n => h0A ▸ hA_mono (Nat.zero_le n))
    refine hsum.trans ?_
    calc Cardinal.sum (fun n : ℕ => relTrdeg (show X ≤ (seq n).A from h0A ▸ hA_mono (Nat.zero_le n)))
        ≤ Cardinal.sum (fun _ : ℕ => (ℵ₀ : Cardinal)) := Cardinal.sum_le_sum _ _ htr_n
      _ = #ℕ * ℵ₀ := Cardinal.sum_const' ℕ ℵ₀
      _ = ℵ₀ * ℵ₀ := by rw [Cardinal.mk_nat]
      _ = ℵ₀ := Cardinal.mul_eq_self le_rfl
  have hYtr_ge : ℵ₀ ≤ relTrdeg hXY := by
    have hXB0 : X ≤ (seq 0).B := h0A ▸ (seq 0).hAB
    have hB0Y : (seq 0).B ≤ Y := (hstep_le 0).trans (le_iSup (fun m => (seq m).A) 1)
    have htr0 : relTrdeg hXB0 = ℵ₀ := (relTrdeg_congr h0A.symm hXB0 (seq 0).hAB).trans (seq 0).hABtr
    rw [← htr0]
    exact relTrdeg_mono hXB0 hB0Y
  have haY : a ∈ Y := (hstep_le 0).trans (le_iSup (fun m => (seq m).A) 1) ha0
  refine ⟨Y, hXY, hYc, hYτ, hYν, f1', f2', f3', f4', le_antisymm hYtr_le hYtr_ge, haY,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hf1' 0 ⟨x, h0A.symm ▸ x.2⟩).trans (h0f1 x)
  · intro x
    exact (hf2' 0 ⟨x, h0A.symm ▸ x.2⟩).trans (h0f2 x)
  · intro x
    exact (hf3'_B 0 ⟨x, (seq 0).hAB (h0A.symm ▸ x.2)⟩).trans (h0f3 x)
  · intro x
    exact (hf4'_B 0 ⟨x, (seq 0).hAB (h0A.symm ▸ x.2)⟩).trans (h0f4 x)
  · intro y
    have hyB : (y : K) ∈ (⨆ n, (seq n).B : IF (k := k) (K := K)) := hY_eq_B.le y.2
    obtain ⟨n, hn⟩ := (mem_iSup_of_directed hB_dir).mp hyB
    have hBnY : (seq n).B ≤ Y := (hstep_le n).trans (le_iSup (fun m => (seq m).A) (n + 1))
    have hAn1Y : (seq (n + 1)).A ≤ Y := le_iSup (fun m => (seq m).A) (n + 1)
    have hpsi34 : (Psi (restrictAut τ hYτ) f3' f4' y : K) =
        Psi (restrictAut τ (seq n).hBτ) (seq n).f3 (seq n).f4 ⟨y, hn⟩ :=
      Psi_ext_sub hBnY (fun _ => rfl) (hf3'_B n) (hf4'_B n) ⟨y, hn⟩
    rw [hpsi34, (seq n).hcompat ⟨y, hn⟩]
    have hyA : (y : K) ∈ (seq (n + 1)).A := hstep_le n hn
    have hpsi12 : (Psi (restrictAut τ hYτ) f1' f2' y : K) =
        Psi (restrictAut τ (seq (n + 1)).hAτ) (seq (n + 1)).f1 (seq (n + 1)).f2 ⟨y, hyA⟩ :=
      Psi_ext_sub hAn1Y (fun _ => rfl) (hf1' (n + 1)) (hf2' (n + 1)) ⟨y, hyA⟩
    rw [hpsi12]
    exact Psi_ext_glob (fun _ => rfl) (fun z => (hstep_g1 n z).symm)
      (fun z => (hstep_g2 n z).symm) ⟨y, hyA⟩

private structure State (k K : Type) [Field k] [Field K] [Algebra k K]
    (τ ν : K ≃ₐ[k] K) where
  X : IntermediateField k K
  hXc : IsAlgClosed X
  hXτ : X.map τ.toAlgHom = X
  hXν : X.map ν.toAlgHom = X
  f1 : X ≃ₐ[k] X
  f2 : X ≃ₐ[k] X
  f3 : X ≃ₐ[k] X
  f4 : X ≃ₐ[k] X
  heq : ∀ x : X, ν (Psi (restrictAut τ hXτ) f3 f4 x) = Psi (restrictAut τ hXτ) f1 f2 x

private def State.Le {τ ν : K ≃ₐ[k] K} (s t : State k K τ ν) : Prop :=
  ∃ h : s.X ≤ t.X,
    (∀ x : s.X, (t.f1 ⟨x, h x.2⟩ : K) = s.f1 x) ∧
    (∀ x : s.X, (t.f2 ⟨x, h x.2⟩ : K) = s.f2 x) ∧
    (∀ x : s.X, (t.f3 ⟨x, h x.2⟩ : K) = s.f3 x) ∧
    (∀ x : s.X, (t.f4 ⟨x, h x.2⟩ : K) = s.f4 x)

private theorem State.le_refl {τ ν : K ≃ₐ[k] K} (s : State k K τ ν) : State.Le s s :=
  ⟨le_rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem State.le_trans {τ ν : K ≃ₐ[k] K} {s t u : State k K τ ν}
    (h1 : State.Le s t) (h2 : State.Le t u) : State.Le s u := by
  obtain ⟨hst, hf1, hf2, hf3, hf4⟩ := h1
  obtain ⟨htu, hg1, hg2, hg3, hg4⟩ := h2
  exact ⟨hst.trans htu,
    fun x => (hg1 ⟨x, hst x.2⟩).trans (hf1 x),
    fun x => (hg2 ⟨x, hst x.2⟩).trans (hf2 x),
    fun x => (hg3 ⟨x, hst x.2⟩).trans (hf3 x),
    fun x => (hg4 ⟨x, hst x.2⟩).trans (hf4 x)⟩

private def State.bot [IsAlgClosed k] (τ ν : K ≃ₐ[k] K) : State k K τ ν where
  X := ⊥
  hXc := isAlgClosed_bot
  hXτ := by
    ext x
    rw [mem_shift, IntermediateField.mem_bot, IntermediateField.mem_bot]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, by rw [← τ.apply_symm_apply x, ← hr, τ.commutes]⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, by rw [← hr, τ.symm.commutes]⟩
  hXν := by
    ext x
    rw [mem_shift, IntermediateField.mem_bot, IntermediateField.mem_bot]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, by rw [← ν.apply_symm_apply x, ← hr, ν.commutes]⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, by rw [← hr, ν.symm.commutes]⟩
  f1 := 1
  f2 := 1
  f3 := 1
  f4 := 1
  heq := fun x => by
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp x.2
    have hx : (x : K) = algebraMap k K r := hr.symm
    have hpsi (g : (⊥ : IF (k := k) (K := K)) ≃ₐ[k] (⊥ : IF (k := k) (K := K))) :
        (Psi g 1 1 x : K) = x := by
      simp [Psi]
    rw [hpsi, hx, ν.commutes]

private theorem State.exists_iSup [IsAlgClosed K] {τ ν : K ≃ₐ[k] K} {ι : Type} [Nonempty ι]
    (S : ι → State k K τ ν)
    (hdir : ∀ i j, ∃ m, State.Le (S i) (S m) ∧ State.Le (S j) (S m)) :
    ∃ T : State k K τ ν, T.X = (⨆ i, (S i).X : IF (k := k) (K := K)) ∧
      ∀ i, State.Le (S i) T := by
  have hXdir : Directed (· ≤ ·) (fun i => (S i).X) := fun i j => by
    obtain ⟨m, him, hjm⟩ := hdir i j
    exact ⟨m, him.choose, hjm.choose⟩
  let Y : IF (k := k) (K := K) := ⨆ i, (S i).X
  have hYc : IsAlgClosed Y := isAlgClosed_iSup_of_directed hXdir (fun i => (S i).hXc)
  have hYτ : Y.map τ.toAlgHom = Y := map_iSup_eq_of_inv hXdir τ (fun i => (S i).hXτ)
  have hYν : Y.map ν.toAlgHom = Y := map_iSup_eq_of_inv hXdir ν (fun i => (S i).hXν)
  have hc1 : ∀ i j (hij : (S i).X ≤ (S j).X) (x : (S i).X),
      ((S j).f1 ⟨x, hij x.2⟩ : K) = (S i).f1 x := by
    intro i j hij x
    obtain ⟨m, ⟨him, h1i, _⟩, ⟨hjm, h1j, _⟩⟩ := hdir i j
    rw [← h1i x, ← h1j ⟨x, hij x.2⟩]
  have hc2 : ∀ i j (hij : (S i).X ≤ (S j).X) (x : (S i).X),
      ((S j).f2 ⟨x, hij x.2⟩ : K) = (S i).f2 x := by
    intro i j hij x
    obtain ⟨m, ⟨him, _, h2i, _⟩, ⟨hjm, _, h2j, _⟩⟩ := hdir i j
    rw [← h2i x, ← h2j ⟨x, hij x.2⟩]
  have hc3 : ∀ i j (hij : (S i).X ≤ (S j).X) (x : (S i).X),
      ((S j).f3 ⟨x, hij x.2⟩ : K) = (S i).f3 x := by
    intro i j hij x
    obtain ⟨m, ⟨him, _, _, h3i, _⟩, ⟨hjm, _, _, h3j, _⟩⟩ := hdir i j
    rw [← h3i x, ← h3j ⟨x, hij x.2⟩]
  have hc4 : ∀ i j (hij : (S i).X ≤ (S j).X) (x : (S i).X),
      ((S j).f4 ⟨x, hij x.2⟩ : K) = (S i).f4 x := by
    intro i j hij x
    obtain ⟨m, ⟨him, _, _, _, h4i⟩, ⟨hjm, _, _, _, h4j⟩⟩ := hdir i j
    rw [← h4i x, ← h4j ⟨x, hij x.2⟩]
  obtain ⟨f1, hf1⟩ := glue_directed hXdir (fun i => (S i).f1) hc1
  obtain ⟨f2, hf2⟩ := glue_directed hXdir (fun i => (S i).f2) hc2
  obtain ⟨f3, hf3⟩ := glue_directed hXdir (fun i => (S i).f3) hc3
  obtain ⟨f4, hf4⟩ := glue_directed hXdir (fun i => (S i).f4) hc4
  have heq : ∀ y : Y, ν (Psi (restrictAut τ hYτ) f3 f4 y) = Psi (restrictAut τ hYτ) f1 f2 y := by
    intro y
    obtain ⟨i, hi⟩ := (mem_iSup_of_directed hXdir).mp y.2
    have hle : (S i).X ≤ Y := le_iSup (fun j => (S j).X) i
    have h34 := Psi_ext_sub hle (τX := restrictAut τ (S i).hXτ) (τY := restrictAut τ hYτ) (fun _ => rfl) (hf3 i) (hf4 i) ⟨y, hi⟩
    have h12 := Psi_ext_sub hle (τX := restrictAut τ (S i).hXτ) (τY := restrictAut τ hYτ) (fun _ => rfl) (hf1 i) (hf2 i) ⟨y, hi⟩
    change ν (Psi (restrictAut τ hYτ) f3 f4 ⟨y, hle hi⟩ : K) =
      (Psi (restrictAut τ hYτ) f1 f2 ⟨y, hle hi⟩ : K)
    rw [h34, h12]
    exact (S i).heq ⟨y, hi⟩
  exact ⟨⟨Y, hYc, hYτ, hYν, f1, f2, f3, f4, heq⟩, rfl,
    fun i => ⟨le_iSup (fun j => (S j).X) i, hf1 i, hf2 i, hf3 i, hf4 i⟩⟩

private structure Prefix (k K : Type) [Field k] [Field K] [Algebra k K]
    (τ ν : K ≃ₐ[k] K) {ι : Type} (r : ι → ι → Prop) (b : ι → K) where
  dom : Set ι
  lower : ∀ x y, r x y → y ∈ dom → x ∈ dom
  val : ∀ x, x ∈ dom → State k K τ ν
  mono : ∀ x y (hx : x ∈ dom) (hy : y ∈ dom), (x = y ∨ r x y) → State.Le (val x hx) (val y hy)
  trdeg_le : ∀ x (hx : x ∈ dom), Algebra.trdeg k (val x hx).X ≤ max ℵ₀ #{ y : ι // r y x }
  mem_b : ∀ x (hx : x ∈ dom), b x ∈ (val x hx).X

private def Prefix.Le {τ ν : K ≃ₐ[k] K} {ι : Type} {r : ι → ι → Prop} {b : ι → K}
    (p q : Prefix k K τ ν r b) : Prop :=
  ∃ h : p.dom ⊆ q.dom, ∀ x (hx : x ∈ p.dom), p.val x hx = q.val x (h hx)

private theorem transfinite_main [IsAlgClosed k] [IsAlgClosed K] (hK : ℵ₀ < Algebra.trdeg k K)
    (τ ν : K ≃ₐ[k] K)
    (hmove : ∀ D : IF (k := k) (K := K), IsAlgClosed D → ℵ₀ ≤ Algebra.trdeg D K →
      ∃ a : K, AlgebraicIndependent D ![a, τ a]) :
    ∃ f1 f2 f3 f4 : K ≃ₐ[k] K, ν = Psi τ f1 f2 * (Psi τ f3 f4)⁻¹ := by
  classical
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' k K
  obtain ⟨r, hr, htype⟩ := Cardinal.exists_ord_eq ι
  have hseg_lt (x : ι) : #{ y : ι // r y x } < Algebra.trdeg k K := by
    rw [← hb.cardinalMk_eq_trdeg, ← Ordinal.card_typein x, ← Cardinal.lt_ord, htype]
    exact Ordinal.typein_lt_type r x
  let : Preorder (Prefix k K τ ν r b) :=
    { le := Prefix.Le
      le_refl := fun p => ⟨Set.Subset.rfl, fun _ _ => rfl⟩
      le_trans := fun p q s ⟨hpq, h1⟩ ⟨hqs, h2⟩ =>
        ⟨hpq.trans hqs, fun x hx => (h1 x hx).trans (h2 x (hpq hx))⟩ }
  have hzorn : ∀ c : Set (Prefix k K τ ν r b), IsChain (· ≤ ·) c →
      ∃ ub : Prefix k K τ ν r b, ∀ p ∈ c, p ≤ ub := by
    intro c hch
    let D : Set ι := ⋃ p ∈ c, p.dom
    have hlower : ∀ x y, r x y → y ∈ D → x ∈ D := by
      intro x y hxy hy
      rcases Set.mem_iUnion₂.mp hy with ⟨p, hpc, hyp⟩
      exact Set.mem_iUnion₂.mpr ⟨p, hpc, p.lower x y hxy hyp⟩
    have hex : ∀ x, x ∈ D → ∃ p ∈ c, x ∈ p.dom := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨p, hpc, hxp⟩
      exact ⟨p, hpc, hxp⟩
    have huniq : ∀ (p q : Prefix k K τ ν r b) (hp : p ∈ c) (hq : q ∈ c)
        (x : ι) (hxp : x ∈ p.dom) (hxq : x ∈ q.dom), p.val x hxp = q.val x hxq := by
      intro p q hp hq x hxp hxq
      rcases hch.total hp hq with ⟨hsub, heq⟩ | ⟨hsub, heq⟩
      · exact heq x hxp
      · exact (heq x hxq).symm
    let val : ∀ x, x ∈ D → State k K τ ν := fun x hx =>
      let p := (hex x hx).choose
      p.val x (hex x hx).choose_spec.2
    have hval_eq (p : Prefix k K τ ν r b) (hp : p ∈ c) (x : ι) (hxp : x ∈ p.dom) (hxD : x ∈ D) :
        val x hxD = p.val x hxp :=
      huniq (hex x hxD).choose p (hex x hxD).choose_spec.1 hp x (hex x hxD).choose_spec.2 hxp
    have hmono : ∀ x y (hx : x ∈ D) (hy : y ∈ D), (x = y ∨ r x y) →
        State.Le (val x hx) (val y hy) := by
      intro x y hx hy hxy
      obtain ⟨p, hpc, hxp⟩ := hex x hx
      obtain ⟨q, hqc, hyq⟩ := hex y hy
      rcases hch.total hpc hqc with ⟨hpq, _⟩ | ⟨hqp, _⟩
      · rw [hval_eq q hqc x (hpq hxp) hx, hval_eq q hqc y hyq hy]
        exact q.mono x y _ _ hxy
      · rw [hval_eq p hpc x hxp hx, hval_eq p hpc y (hqp hyq) hy]
        exact p.mono x y _ _ hxy
    have htr : ∀ x (hx : x ∈ D), Algebra.trdeg k (val x hx).X ≤ max ℵ₀ #{ y : ι // r y x } := by
      intro x hx
      obtain ⟨p, hpc, hxp⟩ := hex x hx
      rw [hval_eq p hpc x hxp hx]
      exact p.trdeg_le x hxp
    have hmem : ∀ x (hx : x ∈ D), b x ∈ (val x hx).X := by
      intro x hx
      obtain ⟨p, hpc, hxp⟩ := hex x hx
      rw [hval_eq p hpc x hxp hx]
      exact p.mem_b x hxp
    refine ⟨⟨D, hlower, val, hmono, htr, hmem⟩, fun p hp => ?_⟩
    have hsub : p.dom ⊆ D := fun x hx => Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩
    exact ⟨hsub, fun x hx => (hval_eq p hp x hx (hsub hx)).symm⟩
  obtain ⟨m, hm⟩ := zorn_le hzorn
  have hm_univ : m.dom = Set.univ := by
    by_contra hne
    have hcomp_ne : (m.domᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      exact hne
    let x₀ : ι := hr.wf.min m.domᶜ hcomp_ne
    have hx₀_not : x₀ ∉ m.dom := hr.wf.min_mem m.domᶜ hcomp_ne
    have hlt_mem : ∀ y, r y x₀ → y ∈ m.dom := by
      intro y hy
      by_contra hynot
      exact hr.wf.not_lt_min m.domᶜ hynot hy
    have hmem_lt : ∀ y, y ∈ m.dom → r y x₀ := by
      intro y hy
      rcases trichotomous_of r y x₀ with h | rfl | h
      · exact h
      · exact False.elim (hx₀_not hy)
      · exact False.elim (hx₀_not (m.lower x₀ y h hy))
    have hex_prev : ∃ s_prev : State k K τ ν,
        (∀ y (hy : y ∈ m.dom), State.Le (m.val y hy) s_prev) ∧
        Algebra.trdeg k s_prev.X ≤ max ℵ₀ #{ y : ι // r y x₀ } := by
      by_cases hseg_ne : Nonempty { y : ι // r y x₀ }
      · obtain ⟨s_prev, hsX, hsle⟩ := State.exists_iSup
          (fun y : { y : ι // r y x₀ } => m.val y.1 (hlt_mem y.1 y.2))
          (fun y z => by
            rcases trichotomous_of r y.1 z.1 with h | heq | h
            · exact ⟨z, m.mono y.1 z.1 _ _ (Or.inr h), State.le_refl _⟩
            · exact ⟨y, State.le_refl _, m.mono z.1 y.1 _ _ (Or.inl heq.symm)⟩
            · exact ⟨y, State.le_refl _, m.mono z.1 y.1 _ _ (Or.inr h)⟩)
        refine ⟨s_prev, fun y hy => hsle ⟨y, hmem_lt y hy⟩, ?_⟩
        rw [hsX]
        have hsub_le (y : { y : ι // r y x₀ }) :
            #{ z : ι // r z y.1 } ≤ #{ z : ι // r z x₀ } :=
          Cardinal.mk_le_of_injective (f := fun z => ⟨z.1, trans_of r z.2 y.2⟩)
            (fun _ _ h => Subtype.ext (congrArg (Subtype.val : { z : ι // r z x₀ } → ι) h))
        calc Algebra.trdeg k (⨆ y : { y : ι // r y x₀ }, (m.val y.1 (hlt_mem y.1 y.2)).X :
                IF (k := k) (K := K))
            ≤ Cardinal.sum (fun y : { y : ι // r y x₀ } =>
                Algebra.trdeg k (m.val y.1 (hlt_mem y.1 y.2)).X) := trdeg_iSup_le
          _ ≤ Cardinal.sum (fun _ : { y : ι // r y x₀ } => max ℵ₀ #{ z : ι // r z x₀ }) :=
              Cardinal.sum_le_sum _ _ (fun y =>
                (m.trdeg_le y.1 (hlt_mem y.1 y.2)).trans (max_le_max_left ℵ₀ (hsub_le y)))
          _ = #{ y : ι // r y x₀ } * max ℵ₀ #{ z : ι // r z x₀ } := Cardinal.sum_const' _ _
          _ ≤ max ℵ₀ #{ z : ι // r z x₀ } * max ℵ₀ #{ z : ι // r z x₀ } :=
              mul_le_mul' (le_max_right _ _) le_rfl
          _ = max ℵ₀ #{ z : ι // r z x₀ } := Cardinal.mul_eq_self (le_max_left _ _)
      · refine ⟨State.bot τ ν, fun y hy => False.elim (hseg_ne ⟨⟨y, hmem_lt y hy⟩⟩), ?_⟩
        change Algebra.trdeg k (⊥ : IF (k := k) (K := K)) ≤ _
        rw [trdeg_bot]
        exact bot_le
    obtain ⟨s_prev, hprev_le, hprev_tr⟩ := hex_prev
    have hprev_lt : Algebra.trdeg k s_prev.X < Algebra.trdeg k K :=
      lt_of_le_of_lt hprev_tr (max_lt hK (hseg_lt x₀))
    obtain ⟨Y, hXY, hYc, hYτ, hYν, f1', f2', f3', f4', hYtr, hbY, hf1', hf2', hf3', hf4', heq'⟩ :=
      succ_step hK τ ν hmove s_prev.hXc hprev_lt s_prev.hXτ s_prev.hXν
        s_prev.f1 s_prev.f2 s_prev.f3 s_prev.f4 s_prev.heq (b x₀)
    let s_new : State k K τ ν := ⟨Y, hYc, hYτ, hYν, f1', f2', f3', f4', heq'⟩
    have hle_new : State.Le s_prev s_new := ⟨hXY, hf1', hf2', hf3', hf4'⟩
    have hnew_tr : Algebra.trdeg k s_new.X ≤ max ℵ₀ #{ y : ι // r y x₀ } := by
      have hsum : Algebra.trdeg k s_new.X = Algebra.trdeg k s_prev.X + ℵ₀ := by
        rw [← hYtr]; exact (relTrdeg_add hXY).symm
      rw [hsum]
      calc Algebra.trdeg k s_prev.X + ℵ₀
          ≤ max ℵ₀ #{ y : ι // r y x₀ } + ℵ₀ := add_le_add hprev_tr le_rfl
        _ ≤ max ℵ₀ #{ y : ι // r y x₀ } + max ℵ₀ #{ y : ι // r y x₀ } :=
            add_le_add le_rfl (le_max_left _ _)
        _ = max ℵ₀ #{ y : ι // r y x₀ } := Cardinal.add_eq_self (le_max_left _ _)
    let m' : Prefix k K τ ν r b :=
      { dom := insert x₀ m.dom
        lower := fun x y hxy hy => by
          rcases Set.mem_insert_iff.mp hy with rfl | hym
          · exact Or.inr (hlt_mem x hxy)
          · exact Or.inr (m.lower x y hxy hym)
        val := fun x hx => if h : x ∈ m.dom then m.val x h else s_new
        mono := fun x y hx hy hxy => by
          by_cases hym : y ∈ m.dom
          · have hxm : x ∈ m.dom := by
              rcases hxy with rfl | hlt
              · exact hym
              · exact m.lower x y hlt hym
            simp only [hxm, hym, ↓reduceDIte]
            exact m.mono x y hxm hym hxy
          · simp only [hym, ↓reduceDIte]
            by_cases hxm : x ∈ m.dom
            · simp only [hxm, ↓reduceDIte]
              exact State.le_trans (hprev_le x hxm) hle_new
            · simp only [hxm, ↓reduceDIte]
              exact State.le_refl s_new
        trdeg_le := fun x hx => by
          by_cases hxm : x ∈ m.dom
          · rw [dif_pos hxm]
            exact m.trdeg_le x hxm
          · rw [dif_neg hxm]
            have hxeq : x = x₀ := (Set.mem_insert_iff.mp hx).resolve_right hxm
            subst hxeq
            exact hnew_tr
        mem_b := fun x hx => by
          by_cases hxm : x ∈ m.dom
          · rw [dif_pos hxm]
            exact m.mem_b x hxm
          · rw [dif_neg hxm]
            have hxeq : x = x₀ := (Set.mem_insert_iff.mp hx).resolve_right hxm
            subst hxeq
            exact hbY }
    have hmm' : m ≤ m' :=
      ⟨Set.subset_insert x₀ m.dom, fun x hx => by simp only [m', hx, ↓reduceDIte]⟩
    have hm'm : m' ≤ m := hm hmm'
    exact hx₀_not (hm'm.choose (Set.mem_insert x₀ m.dom))
  have hmem_all (x : ι) : x ∈ m.dom := hm_univ.symm ▸ Set.mem_univ x
  have : Nonempty ι := Cardinal.mk_ne_zero_iff.mp (by
    rw [hb.cardinalMk_eq_trdeg]
    exact (Cardinal.aleph0_pos.trans hK).ne')
  obtain ⟨s_top, hsX, hsle⟩ := State.exists_iSup
    (fun x : ι => m.val x (hmem_all x))
    (fun x y => by
      rcases trichotomous_of r x y with h | rfl | h
      · exact ⟨y, m.mono x y _ _ (Or.inr h), State.le_refl _⟩
      · exact ⟨x, State.le_refl _, State.le_refl _⟩
      · exact ⟨x, State.le_refl _, m.mono y x _ _ (Or.inr h)⟩)
  have htop : s_top.X = ⊤ := by
    rw [eq_top_iff]
    have hb_mem : ∀ i : ι, b i ∈ s_top.X := fun i =>
      (hsle i).choose (m.mem_b i (hmem_all i))
    have hadj : IntermediateField.adjoin k (range b) ≤ s_top.X :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hb_mem i)
    intro x _
    have halg : IsAlgebraic (IntermediateField.adjoin k (range b)) x :=
      hb.isAlgebraic_field.isAlgebraic x
    exact closedHull_le hadj s_top.hXc (mem_algebraicClosure_iff.mpr halg)
  obtain ⟨f1, hf1⟩ := transportAutTop htop s_top.f1
  obtain ⟨f2, hf2⟩ := transportAutTop htop s_top.f2
  obtain ⟨f3, hf3⟩ := transportAutTop htop s_top.f3
  obtain ⟨f4, hf4⟩ := transportAutTop htop s_top.f4
  refine ⟨f1, f2, f3, f4, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext y
  have hy : y ∈ s_top.X := htop.symm.le trivial
  let x : s_top.X := ⟨y, hy⟩
  change ν (Psi τ f3 f4 x) = Psi τ f1 f2 x
  rw [Psi_ext_glob (τX := restrictAut τ s_top.hXτ) (fun _ => rfl) hf3 hf4 x,
    Psi_ext_glob (τX := restrictAut τ s_top.hXτ) (fun _ => rfl) hf1 hf2 x]
  exact s_top.heq x

end
end MainProof

end OMA.Sol_mo_130401_R1_H3

theorem OMA.solution : OMA.R_mo_130401_R1.H3 := by
  intro k K _ _ _ _ _ hK g hmove
  rw [eq_top_iff]
  intro ν _
  obtain ⟨f1, f2, f3, f4, hν⟩ := OMA.Sol_mo_130401_R1_H3.transfinite_main hK g ν hmove
  rw [hν]
  exact Subgroup.mul_mem _
    (OMA.Sol_mo_130401_R1_H3.Psi_mem_normalClosure g f1 f2)
    (Subgroup.inv_mem _ (OMA.Sol_mo_130401_R1_H3.Psi_mem_normalClosure g f3 f4))
