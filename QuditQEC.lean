module
public import Mathlib
@[expose] public section
/- Copyright 2026 Romain Kocupyr.
Licensed under the Apache License, Version 2.0 (Apache-2.0). -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Qudit
abbrev Word (F : Type) (n : ℕ) := Fin n → F × F

variable {F : Type} [Field F] [Fintype F] {n : ℕ}

/-- A nontrivial unitary additive character. The standard choice is
    exp(2πi Tr(x)/p). Its kernel implements trace orthogonality. -/
structure Phase (F : Type) [Field F] where
  χ : AddChar F ℂ
  nontrivial : ∃ z, χ z ≠ 1
  unitary : ∀ z, conj (χ z) = χ (-z)

def sym (a b : F × F) := a.1*b.2 - a.2*b.1
def pairing (a b : Word F n) := ∑ i, sym (a i) (b i)
def zeros (a : Word F n) := univ.filter (fun i => a i = 0)
def pauliWeight (a : Word F n) := ((zeros a)ᶜ).card
def Z (S : Finset (Word F n)) (U : Finset (Fin n)) :=
  S.filter (fun a => U ⊆ zeros a)
def centralizer (P : Phase F) (S : Finset (Word F n)) :=
  univ.filter (fun e => ∀ a ∈ S, P.χ (pairing a e) = 1)

structure Additive (S : Finset (Word F n)) : Prop where
  zero : 0 ∈ S
  sub : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S

structure Code (P : Phase F) (S : Finset (Word F n)) (k d : ℕ)  : Prop extends Additive S where
  size : S.card = (Fintype.card F) ^ (n-k)
  iso : S ⊆ centralizer P S
  dist : ∀ e ∈ centralizer P S, pauliWeight e < d → e ∈ S

def IsQuditStabilizerCode (q n k d : ℕ) : Prop :=
  k ≤ n ∧ ∃ (F : Type) (_f : Field F) (_ft : Fintype F),
    Fintype.card F = q ∧ ∃ (P : Phase F) (S : Finset (Word F n)), Code P S k d

/-- At zero rate the table uses the minimum nonzero stabilizer weight. -/
def TableCode (q n k d : ℕ) : Prop :=
  k ≤ n ∧ ∃ (F : Type) (_f : Field F) (_ft : Fintype F),
    Fintype.card F = q ∧ ∃ (P : Phase F) (S : Finset (Word F n)), Code P S k d ∧
      (k = 0 → ∀ e ∈ S, pauliWeight e < d → e = 0)

def enumerator (S : Finset (Word F n)) (x y : ℂ) :=
  ∑ e ∈ S, x^(n-pauliWeight e) * y^pauliWeight e

def shadow (S : Finset (Word F n)) (σ : Fin n → ℤ) : ℤ :=
  ∑ a ∈ S, ∏ i, ((if a i = 0 then (Fintype.card F : ℤ) else 0) + σ i)

def partialShadow (q n t : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => partialShadow q n t j +
    (↑(n.factorial / (j.factorial * (n-j).factorial)) : ℤ) *
      ((q:ℤ)^j * (-1:ℤ)^(n-j) * ↑((q^2)^(t-j)))

set_option maxHeartbeats 1500000
variable {S : Finset (Word F n)} {k d : ℕ}

lemma Additive.add (h : Additive S) {a b} (ha : a ∈ S) (hb : b ∈ S) : a+b ∈ S := by
  simpa using h.sub a ha _ (h.sub _ h.zero _ hb)

lemma shift (h : Additive S) {b} (hb : b ∈ S) (f : Word F n → ℂ) :
    ∑ a ∈ S, f (a+b) = ∑ a ∈ S, f a := by
  apply sum_bij' (fun a _ => a+b) (fun a _ => a-b)
  · exact fun a ha => h.add ha hb
  · exact fun a ha => h.sub a ha b hb
  · intros; simp
  · intros; simp
  · intros; rfl

lemma ortho (P : Phase F) (h : Additive S) (e : Word F n) :
    ∑ a ∈ S, P.χ (pairing a e) = if e ∈ centralizer P S then (S.card : ℂ) else 0 := by
  split_ifs with he
  · have hh := (mem_filter.mp he).2
    rw [sum_congr rfl (g := fun _ => (1 : ℂ)) hh]
    simp
  · simp only [centralizer, mem_filter, mem_univ, true_and] at he
    push Not at he
    obtain ⟨b,hb,hne⟩ := he
    have H := shift h hb (fun a => P.χ (pairing a e))
    have L (a : Word F n) : pairing (a+b) e = pairing a e + pairing b e := by
      unfold pairing
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp [sym]; ring
    simp only [L, AddChar.map_add_eq_mul, ← sum_mul] at H
    by_contra ht
    exact hne (mul_left_cancel₀ ht (H.trans (mul_one _).symm))

lemma letter (P : Phase F) (a : F × F) :
    ∑ b : F × F, P.χ (sym a b) =
      if a = 0 then (Fintype.card F : ℂ)^2 else 0 := by
  split_ifs with ha
  · subst a; simp [sym, Fintype.card_prod, pow_two]
  obtain ⟨z,hz⟩ := P.nontrivial
  have ex : ∃ c, sym a c = z := by
    by_cases h : a.1 = 0
    · have h' : a.2 ≠ 0 := fun h2 => ha (Prod.ext h h2)
      exact ⟨(-z/a.2,0), by simp [sym,h]; field_simp⟩
    · exact ⟨(0,z/a.1), by simp [sym]; field_simp⟩
  obtain ⟨c,hc⟩ := ex
  have H := Equiv.sum_comp (Equiv.addRight c) (fun b => P.χ (sym a b))
  have L (b : F × F) : sym a (b+c) = sym a b + z := by
    rw [← hc]; simp [sym]; ring
  simp only [Equiv.coe_addRight, L, AddChar.map_add_eq_mul, ← sum_mul] at H
  by_contra ht
  exact hz (mul_left_cancel₀ ht (H.trans (mul_one _).symm))

lemma phaseProd (P : Phase F) (a b : Word F n) :
    P.χ (pairing a b) = ∏ i, P.χ (sym (a i) (b i)) := by
  unfold pairing
  generalize (univ : Finset (Fin n)) = I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

lemma fourier (P : Phase F) (h : Additive S) (f : Fin n → F × F → ℂ) :
    (S.card : ℂ) * ∑ e ∈ centralizer P S, ∏ i, f i (e i) =
      ∑ a ∈ S, ∏ i, ∑ b : F × F, P.χ (sym (a i) b) * f i b := by
  simp_rw [Fintype.prod_sum, prod_mul_distrib, ← phaseProd]
  rw [sum_comm]
  simp_rw [← sum_mul, ortho P h, ite_mul, zero_mul, ← sum_filter]
  simp [mul_sum]

lemma monoWeight (a : Word F n) (x y : ℂ) :
    (∏ i, if a i = 0 then x else y) = x^(n-pauliWeight a) * y^pauliWeight a := by
  rw [← prod_filter_mul_prod_filter_not univ (fun i => a i = 0)]
  have he : univ.filter (fun i => ¬a i = 0) = (zeros a)ᶜ := by ext; simp [zeros]
  rw [he]
  have hx : ∏ i ∈ zeros a, (if a i = 0 then x else y) = x^(zeros a).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi; rw [ite_eq_left (mem_filter.mp hi).2]
  have hy : ∏ i ∈ (zeros a)ᶜ, (if a i = 0 then x else y) = y^((zeros a)ᶜ).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi; rw [ite_eq_right (by simpa [zeros] using hi)]
  change (∏ i ∈ zeros a, _) * _ = _
  rw [hx,hy]
  have hc : n - pauliWeight a = (zeros a).card := by
    have hh := card_add_card_compl (zeros a)
    rw [Fintype.card_fin] at hh
    unfold pauliWeight; omega
  rw [hc]; rfl

theorem macWilliams (P : Phase F) (h : Additive S) (x y : ℂ) :
    (S.card : ℂ) * enumerator (centralizer P S) x y =
      enumerator S (x + ((Fintype.card F : ℂ)^2 - 1)*y) (x-y) := by
  have L (a : F × F) :
      ∑ b : F × F, P.χ (sym a b) * (if b = 0 then x else y) =
      if a = 0 then x + ((Fintype.card F : ℂ)^2-1)*y else x-y := by
    have R (b : F × F) : P.χ (sym a b) * (if b = 0 then x else y) =
        (if b = 0 then x-y else 0) + P.χ (sym a b) * y := by
      by_cases hb : b = 0
      · subst b; simp [sym]
      · simp [hb]
    simp_rw [R, sum_add_distrib, ← sum_mul, letter]
    simp; split <;> ring
  have H := fourier P h (fun _ b => if b = 0 then x else y)
  simp_rw [L, monoWeight] at H
  exact H

lemma indicator (a : Word F n) (U : Finset (Fin n)) :
    (∏ i, if i ∈ U then (if a i = 0 then (1:ℂ) else 0) else 1) =
    if U ⊆ zeros a then 1 else 0 := by
  split_ifs with h
  · apply prod_eq_one
    intro i _
    by_cases hi : i ∈ U
    · simp [hi,(mem_filter.mp (h hi)).2]
    · simp [hi]
  · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
    apply prod_eq_zero (mem_univ i)
    simp [zeros] at hn
    simp [hi,hn]

lemma supportTransform (P : Phase F) (h : Additive S) (U : Finset (Fin n)) :
    S.card * (Z (centralizer P S) Uᶜ).card =
      (Z S U).card * (Fintype.card F ^ 2)^U.card := by
  let f : Fin n → F × F → ℂ := fun i b =>
    if i ∈ Uᶜ then (if b = 0 then 1 else 0) else 1
  have H := fourier P h f
  have L (i : Fin n) (a : F × F) :
      ∑ b : F × F, P.χ (sym a b) * f i b =
        (if i ∈ U then (if a = 0 then (1:ℂ) else 0) else 1) *
        (if i ∈ U then (Fintype.card F : ℂ)^2 else 1) := by
    by_cases hi : i ∈ U
    · simp [f, hi, letter]
    · simp [f, hi, sym]
  have E (e : Word F n) : ∏ i, f i (e i) = if Uᶜ ⊆ zeros e then 1 else 0 :=
    indicator e Uᶜ
  simp_rw [E, L, prod_mul_distrib, indicator, ← prod_filter, ← sum_mul] at H
  simp [Z] at H ⊢
  exact_mod_cast H

lemma small (P : Phase F) (h : Code P S k d) (U : Finset (Fin n)) (hu : U.card < d) :
    Z (centralizer P S) Uᶜ = Z S Uᶜ := by
  ext e
  simp only [Z, mem_filter]
  exact ⟨fun ⟨he,hz⟩ => ⟨h.dist e he (lt_of_le_of_lt
    (card_le_card (show (zeros e)ᶜ ⊆ U from fun i hi => by by_contra hh; exact mem_compl.mp hi (hz (mem_compl.mpr hh)))) hu),hz⟩,
    fun ⟨he,hz⟩ => ⟨h.iso he,hz⟩⟩

lemma Zanti {U V : Finset (Fin n)} (h : U ⊆ V) : Z S V ⊆ Z S U :=
  fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, h.trans (mem_filter.mp ha).2⟩

lemma zs (h : Additive S) (U : Finset (Fin n)) : 0 ∈ Z S U := by
  exact mem_filter.mpr ⟨h.zero, fun i _ => mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

lemma chooseSet {α : Type} [Fintype α] {U : Finset α} {r : ℕ}
    (h : r ≤ U.card) : ∃ V ⊆ U, V.card = r := by
  obtain ⟨V,_,hV,hc⟩ := exists_subsuperset_card_eq (empty_subset U) (by simp : (∅ : Finset α).card ≤ r) h
  exact ⟨V,hV,hc⟩

variable {t : ℕ}

lemma pureMDS (P : Phase F) (h : Code P S k (t+1)) (hn : n = 2*t+k)
    (h0 : k = 0 → ∀ e ∈ S, pauliWeight e < t+1 → e = 0)
    (U : Finset (Fin n)) (hu : U.card ≤ t) : Z S Uᶜ = {0} := by
  have eq (V : Finset (Fin n)) (hv : V.card = t) :
      (Z S Vᶜ).card = (Z S V).card := by
    have H := supportTransform P h.toAdditive V
    rw [small P h V (by omega), h.size, hv, show n-k = 2*t by omega, pow_mul,
      mul_comm] at H
    exact Nat.eq_of_mul_eq_mul_right (by positivity) H
  have liftEq (A B : Finset (Fin n)) (ha : A.card = t) (hb : B.card = t)
      (hd : A ⊆ Bᶜ) : Z S Aᶜ = Z S B := by
    have h1 : B ⊆ Aᶜ := by
      intro i hi
      exact mem_compl.mpr fun h' => mem_compl.mp (hd h') hi
    apply eq_of_subset_of_card_le (Zanti h1)
    rw [eq A ha, ← eq B hb]
    exact card_le_card (Zanti hd)
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨zs h.toAdditive _, ?_⟩
  intro e he
  obtain ⟨hes,hz⟩ := mem_filter.mp he
  by_cases hk : k = 0
  · apply h0 hk e hes
    have sub : (zeros e)ᶜ ⊆ U := by
      intro i hi; by_contra hh; exact mem_compl.mp hi (hz (mem_compl.mpr hh))
    exact Nat.lt_succ_of_le ((card_le_card sub).trans hu)
  obtain ⟨A,hUA,_,ha⟩ := exists_subsuperset_card_eq (subset_univ U) hu
    (by simp; omega : t ≤ (univ : Finset (Fin n)).card)
  have heA : e ∈ Z S Aᶜ := Zanti (compl_le_compl hUA) he
  funext i
  by_cases hi : i ∈ A
  · have hB : t ≤ (Aᶜ : Finset (Fin n)).card := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨B,hB',hb⟩ := chooseSet hB
    have hAB : A ⊆ Bᶜ := fun _ hx => mem_compl.mpr fun hy => mem_compl.mp (hB' hy) hx
    have hc : t ≤ ((insert i B)ᶜ).card := by
      rw [card_compl, Fintype.card_fin, card_insert_of_notMem (mem_compl.mp (hAB hi))]; omega
    obtain ⟨C,hC,hc'⟩ := chooseSet hc
    have hCB : C ⊆ Bᶜ := by
      intro j hj
      exact mem_compl.mpr fun hj' => mem_compl.mp (hC hj) (mem_insert_of_mem hj')
    rw [liftEq A B ha hb hAB, ← liftEq C B hc' hb hCB] at heA
    have hni : i ∈ Cᶜ := mem_compl.mpr fun hh => mem_compl.mp (hC hh) (mem_insert_self ..)
    exact (mem_filter.mp ((mem_filter.mp heA).2 hni)).2
  · exact (mem_filter.mp ((mem_filter.mp heA).2 (mem_compl.mpr hi))).2

lemma countPairs (B : Finset (Word F n)) (I : Finset (Fin n)) (f : Word F n → Finset (Fin n)) :
    ∑ a ∈ B, (I ∩ f a).card = ∑ i ∈ I, (B.filter fun a => i ∈ f a).card := by
  simp_rw [← Finset.filter_mem_eq_inter, card_filter]
  rw [sum_comm]

lemma bush (h : Additive S) (ht : 3 ≤ t) (hn : n+1 = Fintype.card F ^ 2 + t)
    (cnt : ∀ U : Finset (Fin n), U.card ≤ t →
      (Z S U).card = (Fintype.card F ^ 2)^(t-U.card)) :
    Even (Fintype.card F ^ 2) := by
  let Q := Fintype.card F ^ 2
  have hq : 1 < Q := one_lt_pow₀ (Fintype.one_lt_card) (by decide)
  change n+1 = Q+t at hn
  have single (U : Finset (Fin n)) (hu : U.card = t) : Z S U = {0} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (zs h U))
    simp [cnt U hu.le,hu]
  have bound (a : Word F n) (ha : a ∈ S) (hne : a ≠ 0) : (zeros a).card < t := by
    by_contra! hle
    obtain ⟨U,hu,hc⟩ := chooseSet hle
    have H : a ∈ Z S U := mem_filter.mpr ⟨ha,hu⟩
    rw [single U hc] at H
    exact hne (mem_singleton.mp H)
  have noGap (a : Word F n) (ha : a ∈ S) (hne : a ≠ 0) :
      (zeros a).card ≠ t-2 := by
    intro he
    let I := zeros a
    have hi : I.card = t-2 := he
    let B := (Z S I).erase 0
    have hb : B.card = Q^2 - 1 := by
      unfold B
      rw [card_erase_of_mem (zs h _), cnt I (by omega), show t-I.card = 2 by omega]
    have c := countPairs B Iᶜ zeros
    have fiber (i : Fin n) (hi' : i ∈ Iᶜ) : (B.filter fun b => i ∈ zeros b).card = Q-1 := by
      have hh : B.filter (fun b => i ∈ zeros b) = (Z S (insert i I)).erase 0 := by
        ext b; simp [B,Z,insert_subset_iff]; tauto
      have ci : (insert i I).card = t-1 := by
        rw [card_insert_of_notMem (mem_compl.mp hi')]; omega
      rw [hh, card_erase_of_mem (zs h _), cnt _ (by omega), show t-(insert i I).card = 1 by omega, pow_one]
    rw [sum_congr rfl fiber, sum_const, smul_eq_mul, card_compl, Fintype.card_fin,
      show n-I.card = Q+1 by omega] at c
    have lt : (∑ b ∈ B, (Iᶜ ∩ zeros b).card) < ∑ _b ∈ B, 1 := by
      apply sum_lt_sum
      · intro b hbb
        obtain ⟨hne',hh⟩ := mem_erase.mp hbb
        obtain ⟨hs,hsub⟩ := mem_filter.mp hh
        have hg := bound b hs hne'
        rw [inter_comm, ← sdiff_eq_inter_compl, card_sdiff_of_subset hsub]
        change I.card = t-2 at hi
        omega
      · refine ⟨a, mem_erase.mpr ⟨hne,mem_filter.mpr ⟨ha, Subset.rfl⟩⟩, ?_⟩
        simp [I]
    rw [c, sum_const, smul_eq_mul, mul_one, hb] at lt
    have e : (Q+1)*(Q-1)+1 = Q^2 := by
      have eq : Q = Q-1+1 := by omega
      nth_rw 1 3 [eq]; ring
    omega
  obtain ⟨H,_,hH⟩ := chooseSet (show t-3 ≤ (univ : Finset (Fin n)).card by simp; omega)
  have ex : 1 < (Z S H).card := by
    rw [cnt H (by omega)]
    exact one_lt_pow₀ hq (by omega)
  obtain ⟨a,ha,ha0⟩ := exists_mem_ne ex 0
  obtain ⟨has,haz⟩ := mem_filter.mp ha
  have ba := bound a has ha0
  have hq4 : 4 ≤ Q := by
    have hc : 2 ≤ Fintype.card F := Fintype.one_lt_card
    unfold Q; nlinarith
  obtain ⟨D,hD,hd⟩ := chooseSet (show 2 ≤ ((zeros a)ᶜ).card by rw [card_compl,Fintype.card_fin]; omega)
  let J := H ∪ D
  have dis : Disjoint H D := disjoint_left.mpr fun _ h1 h2 => mem_compl.mp (hD h2) (haz h1)
  have hj : J.card = t-1 := by unfold J; rw [card_union_of_disjoint dis]; omega
  let B := Z S J
  have cb : B.card = Q := by
    unfold B; rw [cnt _ (by omega), show t-J.card = 1 by omega, pow_one]
  let f : Word F n → Finset (Fin n) := fun b => zeros (a-b)
  have fiber (i : Fin n) (hi : i ∈ Jᶜ) : (B.filter fun b => i ∈ f b).card = 1 := by
    have inj : Set.InjOn (fun b : Word F n => b i) ↑B := by
      intro b hb c hc he
      obtain ⟨hbs,hbz⟩ := mem_filter.mp hb
      obtain ⟨hcs,hcz⟩ := mem_filter.mp hc
      have hm : b-c ∈ Z S (insert i J) := by
        refine mem_filter.mpr ⟨h.sub _ hbs _ hcs,insert_subset_iff.mpr ⟨?_,?_⟩⟩
        · simp [zeros,he]
        · intro j hj'
          simp [zeros,(mem_filter.mp (hbz hj')).2,(mem_filter.mp (hcz hj')).2]
      rw [single _ (by rw [card_insert_of_notMem (mem_compl.mp hi)]; omega)] at hm
      exact sub_eq_zero.mp (mem_singleton.mp hm)
    have all : B.image (fun b => b i) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn inj, cb,card_univ,Fintype.card_prod]
      exact le_of_eq (pow_two _).symm
    obtain ⟨b,hb,he⟩ := mem_image.mp (show a i ∈ B.image (fun b => b i) by rw [all]; simp)
    rw [show (B.filter fun c => i ∈ f c) = {b} from by
          apply eq_singleton_iff_unique_mem.mpr
          refine ⟨mem_filter.mpr ⟨hb,by simp [f,zeros,he]⟩,?_⟩
          intro c hc
          obtain ⟨hc',hc''⟩ := mem_filter.mp hc
          simp [f,zeros,sub_eq_zero] at hc''
          exact inj hc' hb (hc''.symm.trans he.symm)]
    simp
  have c := countPairs B Jᶜ f
  rw [sum_congr rfl fiber,sum_const,smul_eq_mul,mul_one,card_compl,Fintype.card_fin,
    show n-J.card = Q by omega] at c
  change Even Q
  rw [← c]
  apply Finset.even_sum
  intro b hb
  obtain ⟨hbs,hbz⟩ := mem_filter.mp hb
  have ha' : J ∩ f b = H := by
    ext i
    by_cases hi : i ∈ J
    · have hbi := (mem_filter.mp (hbz hi)).2
      simp only [mem_inter,hi,true_and,f,zeros,mem_filter,mem_univ,Pi.sub_apply,hbi,sub_zero]
      constructor
      · intro hh
        rcases mem_union.mp hi with h1|h2
        · exact h1
        · exact False.elim (mem_compl.mp (hD h2) (mem_filter.mpr ⟨mem_univ _,hh⟩))
      · exact fun h1 => (mem_filter.mp (haz h1)).2
    · exact iff_of_false (fun hh => hi (mem_inter.mp hh).1) (fun hh => hi (mem_union_left _ hh))
  have ne : a-b ≠ 0 := by
    intro he
    have eq : f b = univ := by unfold f; rw [he]; simp [zeros]
    rw [eq,inter_univ] at ha'
    have hh := congrArg Finset.card ha'; omega
  have H1 := bound _ (h.sub _ has _ hbs) ne
  have H2 := noGap _ (h.sub _ has _ hbs) ne
  have hsplit : (Jᶜ ∩ f b).card + H.card = (f b).card := by
    rw [← ha',inter_comm Jᶜ,inter_comm J,← sdiff_eq_inter_compl,card_sdiff_add_card_inter]
  change (f b).card < t at H1
  change (f b).card ≠ t-2 at H2
  have : (Jᶜ ∩ f b).card = 0 ∨ (Jᶜ ∩ f b).card = 2 := by omega
  rcases this with e|e <;> rw [e] <;> decide

def L (P : Phase F) (s : ℤ) (a b : F × F) : ℂ :=
  (if a = b then (Fintype.card F : ℂ) else 0) + s * P.χ (sym a b)

lemma herm (P : Phase F) (s : ℤ) (a b : F × F) :
    conj (L P s a b) = L P s b a := by
  have he : -sym a b = sym b a := by unfold sym; ring
  simp [L,P.unitary,he,eq_comm,apply_ite]

lemma squareL (P : Phase F) (s : ℤ) (hs : s = 1 ∨ s = -1) (a b : F × F) :
    ∑ c : F × F, L P s a c * L P s c b = (2 * Fintype.card F : ℂ) * L P s a b := by
  have K (c : F × F) : P.χ (sym a c) * P.χ (sym c b) = P.χ (sym (a-b) c) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; simp [sym]; ring
  have H (c : F × F) :
      L P s a c * L P s c b =
        (if a = c then (Fintype.card F : ℂ) * L P s c b else 0) +
        (if c = b then (s:ℂ) * P.χ (sym a c) * Fintype.card F else 0) +
        P.χ (sym (a-b) c) := by
    rw [← K]
    unfold L
    rcases hs with rfl|rfl <;> push_cast <;> split_ifs <;> ring
  simp_rw [H, sum_add_distrib, letter]
  simp [L,sub_eq_zero]; split <;> ring

def tensorL (P : Phase F) (σ : Fin n → ℤ) (a b : Word F n) :=
  ∏ i, L P (σ i) (a i) (b i)

lemma gram (P : Phase F) (σ : Fin n → ℤ) (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    (a b : Word F n) :
    ∑ c : Word F n, tensorL P σ a c * conj (tensorL P σ b c) =
      (2 * Fintype.card F : ℂ)^n * tensorL P σ a b := by
  simp only [tensorL,map_prod,herm,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i c => L P (σ i) (a i) c * L P (σ i) c (b i))]
  simp_rw [fun i => squareL P _ (hs i) (a i) (b i),prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,mul_pow]

theorem rains (P : Phase F) (h : Additive S) (hi : S ⊆ centralizer P S)
    (σ : Fin n → ℤ) (hs : ∀ i, σ i = 1 ∨ σ i = -1) : 0 ≤ shadow S σ := by
  let f (a : Word F n) : ℂ := ∏ i, ((if a i = 0 then (Fintype.card F : ℂ) else 0) + σ i)
  have ht (a b : Word F n) (ha : a ∈ S) (hb : b ∈ S) :
      tensorL P σ a b = f (a-b) := by
    have H := (mem_filter.mp (hi hb)).2 a ha
    rw [← one_mul (f _), ← H, phaseProd]
    unfold tensorL f
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases he : a i = b i
    · simp [L,he,sym,mul_comm]
    · simp [L,sub_eq_zero,he,mul_comm]
  have sums (b : Word F n) (hb : b ∈ S) :
      ∑ a ∈ S, tensorL P σ a b = (shadow S σ : ℂ) := by
    have hn : -b ∈ S := by simpa using h.sub _ h.zero _ hb
    rw [sum_congr rfl (fun a ha => ht a b ha hb)]
    simp_rw [sub_eq_add_neg, shift h hn f]
    simp [shadow,f,apply_ite]
  let g (c : Word F n) := ∑ a ∈ S, tensorL P σ a c
  have E : (∑ c, g c * conj (g c)) =
      (2 * Fintype.card F : ℂ)^n * ((S.card : ℂ) * shadow S σ) := by
    unfold g
    simp only [map_sum,mul_sum,sum_mul]
    rw [sum_comm]
    simp_rw [show ∀ b : Word F n, (∑ c : Word F n, ∑ a ∈ S,
      tensorL P σ a c * conj (tensorL P σ b c)) =
        ∑ a ∈ S, (2 * Fintype.card F : ℂ)^n * tensorL P σ a b from
        fun b => by rw [sum_comm]; simp_rw [gram P σ hs]]
    simp_rw [← mul_sum]
    rw [sum_congr rfl sums, sum_const,nsmul_eq_mul]
  have pos : 0 ≤ (∑ c, g c * conj (g c)).re := by
    rw [Complex.re_sum]
    apply sum_nonneg
    intro c _
    simp [Complex.mul_re]; nlinarith [sq_nonneg (g c).re, sq_nonneg (g c).im]
  rw [E] at pos
  have realpos : 0 ≤ (2 * Fintype.card F : ℝ)^n * ((S.card : ℝ) * (shadow S σ : ℝ)) := by
    rw [← Complex.ofReal_re ((2 * Fintype.card F : ℝ)^n * ((S.card : ℝ) * (shadow S σ : ℝ)))]
    push_cast; exact pos
  have hcard : 0 < S.card := card_pos.mpr ⟨0,h.zero⟩
  have res := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right realpos
    (by positivity)) (by positivity)
  exact_mod_cast res

lemma MDS_count (P : Phase F) (h : Code P S k (t+1)) (hn : n = 2*t+k)
    (h0 : k = 0 → ∀ e ∈ S, pauliWeight e < t+1 → e = 0) :
    ∀ U : Finset (Fin n), U.card ≤ t →
      (Z S U).card = (Fintype.card F ^ 2)^(t-U.card) := by
  intro U hu
  have H := supportTransform P h.toAdditive U
  rw [small P h U (by omega), pureMDS P h hn h0 U hu, card_singleton, mul_one,
    h.size,show n-k = 2*t by omega,pow_mul] at H
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (Fintype.card F ^ 2)^U.card by positivity)
  rw [← pow_add,Nat.sub_add_cancel hu]
  exact H.symm

theorem parityBound (q n k t : ℕ) (ht : 3 ≤ t) (hn : n = 2*t+k)
    (hq : n+1 = q^2 + t) (ho : ¬ Even (q^2)) : ¬ TableCode q n k (t+1) := by
  rintro ⟨_,F,ff,ft,rfl,P,S,h,h0⟩
  apply ho
  apply bush h.toAdditive ht hq
  exact MDS_count P h hn h0

theorem oddMDS (q n k t : ℕ) (hk : 0 < k) (ht : 3 ≤ t) (hn : n = 2*t+k)
    (hq : n+1 = q^2 + t) (ho : ¬ Even (q^2)) : ¬ IsQuditStabilizerCode q n k (t+1) := by
  rintro ⟨le,F,ff,ft,hf,P,S,h⟩
  exact parityBound q n k t ht hn hq ho ⟨le,F,ff,ft,hf,P,S,h,by intro; omega⟩

theorem monoD {q n k d D : ℕ} (h : IsQuditStabilizerCode q n k D) (hle : d ≤ D) :
    IsQuditStabilizerCode q n k d := by
  obtain ⟨le,F,ff,ft,hq,P,S,hS⟩ := h
  exact ⟨le,F,ff,ft,hq,P,S,hS.toAdditive,hS.size,hS.iso,
    fun a ha hw => hS.dist a ha (lt_of_lt_of_le hw hle)⟩

def pad (p : F × Word F n) : Word F (n+1) := Fin.cons (p.1,0) p.2

lemma padPair (p : F × Word F n) (e : Word F (n+1)) :
    pairing (pad p) e = p.1 * (e 0).2 + pairing p.2 (fun i => e i.succ) := by
  simp [pairing,Fin.sum_univ_succ,pad,sym]; ring

theorem not_code_of_next_n {q n k d : ℕ} (h : ¬ IsQuditStabilizerCode q (n+1) k d) :
    ¬ IsQuditStabilizerCode q n k d := by
  rintro ⟨le,F,ff,ft,hq,P,S,hS⟩
  apply h
  let T := (univ ×ˢ S : Finset (F × Word F n)).image pad
  have mem (x : F) (a : Word F n) (ha : a ∈ S) : pad (x,a) ∈ T :=
    mem_image.mpr ⟨(x,a),mem_product.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have inj : Function.Injective (pad (F:=F) (n:=n)) := by
    intro a b hab
    apply Prod.ext
    · simpa [pad] using congrArg (fun w : Word F (n+1) => (w 0).1) hab
    · funext i; simpa [pad] using congrFun hab i.succ
  refine ⟨by omega,F,ff,ft,hq,P,T,⟨?_,?_⟩,?_,?_,?_⟩
  · have eq : pad ((0:F),(0:Word F n)) = 0 := by
      funext i; cases i using Fin.cases <;> simp [pad]
    rw [← eq]; exact mem _ _ hS.zero
  · intro a ha b hb
    obtain ⟨⟨x,u⟩,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨y,v⟩,hv,rfl⟩ := mem_image.mp hb
    have eq : pad (x,u) - pad (y,v) = pad (x-y,u-v) := by
      funext i; cases i using Fin.cases <;> simp [pad]
    rw [eq]; exact mem _ _ (hS.sub _ (mem_product.mp hu).2 _ (mem_product.mp hv).2)
  · unfold T
    rw [card_image_of_injective _ inj,card_product,card_univ,hS.size,show n+1-k=n-k+1 by omega,
      pow_succ,mul_comm]
  · intro a ha
    obtain ⟨⟨x,u⟩,hu,rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro b hb
    obtain ⟨⟨y,v⟩,hv,rfl⟩ := mem_image.mp hb
    rw [padPair]
    simpa [pad] using (mem_filter.mp (hS.iso (mem_product.mp hu).2)).2 v (mem_product.mp hv).2
  · intro e he hw
    let a : Word F n := fun i => e i.succ
    have hc := (mem_filter.mp he).2
    have z : (e 0).2 = 0 := by
      by_contra hn
      obtain ⟨u,hu⟩ := P.nontrivial
      have hh := hc _ (mem (u/(e 0).2) 0 hS.zero)
      rw [padPair] at hh
      exact hu (by simpa [pairing,sym,div_mul_cancel₀ _ hn] using hh)
    have ha : a ∈ centralizer P S := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro b hb
      have hh := hc _ (mem 0 b hb)
      rw [padPair] at hh; simpa using hh
    have wt : pauliWeight a ≤ pauliWeight e := by
      apply card_le_card_of_injOn Fin.succ
      · intro i hi; simpa [zeros,a] using hi
      · exact (Fin.succ_injective _).injOn
    have eq : pad ((e 0).1,a) = e := by
      funext i; cases i using Fin.cases <;> simp [pad,a,← z]
    rw [← eq]; exact mem _ _ (hS.dist _ ha (lt_of_le_of_lt wt hw))

/-- Pointwise dual slack propagation when its coefficient C is nonnegative. -/
theorem monoK {q n k K : ℕ} (hq : 1 ≤ q) (hk : k ≤ K) {A C : ℤ} (hc : 0 ≤ C)
    (h : 0 < A - (q : ℤ)^(n-k)*C) : 0 < A - (q : ℤ)^(n-K)*C := by
  have H : (q : ℤ)^(n-K) ≤ (q : ℤ)^(n-k) :=
    pow_le_pow_right₀ (by exact_mod_cast hq) (by omega)
  exact lt_of_lt_of_le h (sub_le_sub_left (mul_le_mul_of_nonneg_right H hc) A)

lemma partial_eq (q n t m : ℕ) (hm : m ≤ n+1) :
    partialShadow q n t m = ∑ j ∈ range m, (n.choose j : ℤ) *
      ((q:ℤ)^j * (-1:ℤ)^(n-j) * ↑((q^2)^(t-j))) := by
  induction m with
  | zero => simp [partialShadow]
  | succ m ih =>
    rw [partialShadow, ih (by omega), sum_range_succ, Nat.choose_eq_factorial_div_factorial
      (show m ≤ n by omega)]

theorem shadowBound (q n k t : ℕ) (hn : n = 2*t+k)
    (neg : partialShadow q n t (n+1) < 0) : ¬ TableCode q n k (t+1) := by
  rintro ⟨le,F,ff,ft,rfl,P,S,h,h0⟩
  let Q := Fintype.card F
  have cnt := MDS_count P h hn h0
  have all (U : Finset (Fin n)) : (Z S U).card = (Q^2)^(t-U.card) := by
    by_cases hu : U.card ≤ t
    · exact cnt U hu
    obtain ⟨V,hv,hc⟩ := chooseSet (show t ≤ U.card by omega)
    have h1 := card_le_card (Zanti (S:=S) hv)
    rw [cnt V hc.le,hc,Nat.sub_self,pow_zero] at h1
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact le_antisymm h1 (card_pos.mpr ⟨_,zs h.toAdditive _⟩)
  let w (j : ℕ) := (Q:ℤ)^j * (-1:ℤ)^(n-j)
  have expand (a : Word F n) :
      (∏ i, ((if a i = 0 then (Q:ℤ) else 0) + (-1:ℤ))) =
      ∑ U ∈ (univ : Finset (Fin n)).powerset, if U ⊆ zeros a then w U.card else 0 := by
    rw [prod_add]
    apply sum_congr rfl
    intro U _
    split_ifs with hU
    · have eq : ∏ i ∈ U, (if a i = 0 then (Q:ℤ) else 0) = (Q:ℤ)^U.card := by
        rw [← prod_const]
        apply prod_congr rfl
        intro i hi; rw [ite_eq_left (mem_filter.mp (hU hi)).2]
      rw [eq,prod_const,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    · obtain ⟨i,hi,he⟩ := Finset.not_subset.mp hU
      simp [zeros] at he
      rw [prod_eq_zero hi (by simp [he]),zero_mul]
  have summ (U : Finset (Fin n)) : (∑ a ∈ S, if U ⊆ zeros a then w U.card else 0) =
      w U.card * ↑((Q^2)^(t-U.card)) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← all U,mul_comm]; rfl
  have nn := rains P h.toAdditive h.iso (fun _ => -1) (fun _ => Or.inr rfl)
  change 0 ≤ ∑ a ∈ S, ∏ i, ((if a i = 0 then (Q:ℤ) else 0) + (-1:ℤ)) at nn
  simp_rw [expand] at nn
  rw [sum_comm] at nn
  simp_rw [summ] at nn
  rw [sum_powerset,card_univ,Fintype.card_fin] at nn
  simp_rw [fun j => sum_powersetCard j (univ : Finset (Fin n))
    (fun i => w i * ↑((Q^2)^(t-i))),card_univ,Fintype.card_fin,nsmul_eq_mul] at nn
  rw [partial_eq _ _ _ _ le_rfl] at neg
  exact (not_lt_of_ge nn) neg

theorem shadowPositiveRate (q n k t : ℕ) (hk : 0 < k) (hn : n = 2*t+k)
    (neg : partialShadow q n t (n+1) < 0) : ¬ IsQuditStabilizerCode q n k (t+1) := by
  rintro ⟨le,F,ff,ft,hf,P,S,h⟩
  exact shadowBound q n k t hn neg ⟨le,F,ff,ft,hf,P,S,h,by intro; omega⟩


end Qudit

