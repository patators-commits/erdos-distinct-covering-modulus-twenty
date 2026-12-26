module

public import ErdosDistinctCoveringModulusTwenty.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

namespace Stage3Shunt

lemma radix {d p n k : ℕ} {S : Finset ℕ} (hp : 0 < p) (capacity : n*p ≤ k)
    (h : A (d*p) k S) : A d n S := by
  intro a
  obtain ⟨r, hr⟩ := h (fun u => a (u / p) + (d : ℤ) * ((u % p : ℕ) : ℤ))
  refine ⟨r, ?_⟩
  intro i hi t
  have hpz : (0 : ℤ) < (p : ℤ) := by omega
  have hnonneg := Int.emod_nonneg t (ne_of_gt hpz)
  have hlt := Int.emod_lt_of_pos t hpz
  let j : ℕ := (t % (p : ℤ)).toNat
  have hjz : (j : ℤ) = t % (p : ℤ) := Int.toNat_of_nonneg hnonneg
  have hj : j < p := by omega
  have hk : j + p*i < k := by
    have hb := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ, Nat.mul_comm p n] at hb; omega
  have hdiv : (j + p*i) / p = i := by
    rw [Nat.add_mul_div_left, Nat.div_eq_of_lt hj, Nat.zero_add]; exact hp
  have hmod : (j + p*i) % p = j := by
    have he := Nat.mod_add_div (j + p*i) p
    rw [hdiv] at he; exact Nat.add_right_cancel he
  have hc : ((d*p : ℕ) : ℤ) = (d : ℤ)*(p : ℤ) := rfl
  simpa only [hdiv, hmod, hjz, hc, Int.add_assoc, Int.mul_assoc,
    ← Int.mul_add, Int.emod_add_mul_ediv] using hr (j+p*i) hk (t / (p : ℤ))

lemma sound {d n : ℕ} {S : Finset ℕ} (h : J d n S) : A d n S := by
  induction h with
  | empty d => intro a; exact ⟨fun _ => 0, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | leaf m =>
    intro a; refine ⟨fun _ => a 0, ?_⟩
    intro i hi t
    have hi0 : i = 0 := by omega
    subst i; refine ⟨m, Finset.mem_singleton_self m, t, ?_⟩
    change a 0 + (m : ℤ)*t - a 0 = (m : ℤ)*t
    omega
  | restrict k _ ih =>
    intro a; obtain ⟨r, hr⟩ := ih a
    refine ⟨r, ?_⟩
    intro i hi t; obtain ⟨m, hm, he⟩ := hr i hi ((k : ℤ)*t)
    rw [← Int.mul_assoc] at he; exact ⟨m, hm, he⟩
  | @pool d x y S T sep _ _ ihS ihT =>
    intro a; obtain ⟨r, hr⟩ := ihS a
    obtain ⟨s, hs⟩ := ihT (fun i => a (x+i))
    refine ⟨fun m => if m ∈ S then r m else s m, ?_⟩
    intro i hi t
    by_cases hix : i < x
    · obtain ⟨m, hm, he⟩ := hr i hix t
      refine ⟨m, Finset.mem_union.mpr (Or.inl hm), ?_⟩
      simpa only [ite_eq_left hm] using he
    · obtain ⟨m, hm, he⟩ := hs (i-x) (by omega) t
      refine ⟨m, Finset.mem_union.mpr (Or.inr hm), ?_⟩
      have heq : x+(i-x) = i := by omega
      simpa only [ite_eq_right (sep m hm), heq] using he
  | contract hp capacity _ ih => exact radix hp capacity ih

lemma scaleJ {d n c : ℕ} {S : Finset ℕ} (hc : 0 < c) (h : J d n S) : J (c*d) n (S.image (fun m => c*m)) := by
  induction h with
  | empty d => simpa using J.empty (c*d)
  | leaf m => simpa using J.leaf (c*m)
  | restrict k _ ih => rw [← Nat.mul_assoc]; exact J.restrict k ih
  | @pool d x y S T sep _ _ ih₁ ih₂ =>
    rw [Finset.image_union]; refine J.pool ?_ ih₁ ih₂
    intro m hm hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hn
    have : b = a := Nat.eq_of_mul_eq_mul_left hc he
    subst b; exact sep a ha hb
  | contract hp cap _ ih => rw [← Nat.mul_assoc] at ih; exact J.contract hp cap ih

lemma W.weaken {P Q : ℕ → Prop} {d n L U : ℕ} (h : W P d n L U) (f : ∀ m, P m → Q m) : W Q d n L U := by
  obtain ⟨S, hs, hb⟩ := h
  refine ⟨S, hs, ?_⟩
  intro m hm; obtain ⟨hu, ho⟩ := hb m hm
  rcases ho with ⟨hn, hp⟩ | hg
  · exact ⟨hu, Or.inl ⟨hn, f m hp⟩⟩
  · exact ⟨hu, Or.inr hg⟩

lemma W.join {P Q R : ℕ → Prop} {d x y L U V : ℕ} (h : W P d x L U) (g : W Q d y (L+U+1) V)
    (sep : ∀ m, P m → Q m → False) (f : ∀ m, P m → R m) (e : ∀ m, Q m → R m) :
    W R d (x+y) L (U+V) := by
  obtain ⟨S, hs, bs⟩ := h
  obtain ⟨T, ht, bt⟩ := g
  have dis : ∀ m ∈ T, m ∉ S := by
    intro m hm hn
    obtain ⟨hu, hu'⟩ := bs m hn
    obtain ⟨_, hv'⟩ := bt m hm
    rcases hu' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hv' with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact sep m hb hd
    · exact ha hc
    · exact hc ha
    · omega
  refine ⟨S ∪ T, J.pool dis hs ht, ?_⟩
  intro m hm
  rcases Finset.mem_union.mp hm with ha | ha
  · obtain ⟨hu, ho⟩ := bs m ha
    rcases ho with ⟨hn, hp⟩ | hg
    · exact ⟨by omega, Or.inl ⟨hn, f m hp⟩⟩
    · exact ⟨by omega, Or.inr hg⟩
  · obtain ⟨hv, ho⟩ := bt m ha
    rcases ho with ⟨hn, hp⟩ | ⟨hn, hg⟩
    · exact ⟨by omega, Or.inl ⟨hn, e m hp⟩⟩
    · exact ⟨by omega, Or.inr ⟨hn, by omega⟩⟩

lemma Build.weaken {P Q : ℕ → Prop} {d n : ℕ} (h : Build P d n) (f : ∀ m, P m → Q m) : Build Q d n := by
  intro L; obtain ⟨U, hu⟩ := h L
  exact ⟨U, hu.weaken f⟩

lemma Build.join {P Q R : ℕ → Prop} {d x y : ℕ} (h : Build P d x) (g : Build Q d y)
    (sep : ∀ m, P m → Q m → False) (f : ∀ m, P m → R m) (e : ∀ m, Q m → R m) :
    Build R d (x+y) := by
  intro L; obtain ⟨U, hu⟩ := h L
  obtain ⟨V, hv⟩ := g (L+U+1)
  exact ⟨U+V, hu.join hv sep f e⟩

lemma Build.up {P : ℕ → Prop} {d n : ℕ} (k : ℕ) (h : Build P d n) : Build P (d*k) n := by
  intro L; obtain ⟨U, S, hs, hb⟩ := h L
  exact ⟨U, S, J.restrict k hs, hb⟩

lemma Build.down {P : ℕ → Prop} {d p n k : ℕ} (hp : 0 < p) (hc : n*p ≤ k) (h : Build P (d*p) k) : Build P d n := by
  intro L; obtain ⟨U, S, hs, hb⟩ := h L
  exact ⟨U, S, J.contract hp hc hs, hb⟩

lemma Build.mul {P : ℕ → Prop} {d n c : ℕ} (hc : 0 < c) (hf : ¬59 ∣ c) (h : Build P d n) :
    Build (fun m => ∃ x, P x ∧ m = c*x) (c*d) n := by
  intro L; obtain ⟨U, S, hs, hb⟩ := h L
  refine ⟨c*U, _, scaleJ hc hs, ?_⟩
  intro m hm; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hu, ho⟩ := hb x hx
  refine ⟨Nat.mul_le_mul_left c hu, ?_⟩
  rcases ho with ⟨hn, hp⟩ | ⟨hn, hg⟩
  · refine Or.inl ⟨?_, x, hp, rfl⟩
    intro he; exact ((show Nat.Prime 59 by decide).dvd_mul.mp he).elim hf hn
  · exact Or.inr ⟨dvd_mul_of_dvd_right hn c, hg.trans (Nat.le_mul_of_pos_left x hc)⟩

lemma packet (p q k : ℕ) (hp : 1 < p) (hq : 0 < q) :
    ∃ S, J (q*p^k) k S ∧ ∀ m ∈ S, q ∣ m ∧ q ≤ m ∧ m ≤ q*p^k := by
  induction k with
  | zero => exact ⟨∅, J.empty _, by simp⟩
  | succ k ih =>
    obtain ⟨S, hs, hb⟩ := ih
    have pos : 0 < q*p^k := Nat.mul_pos hq (pow_pos (by omega) _)
    have lt : q*p^k < q*p^(k+1) := by
      rw [pow_succ, ← Nat.mul_assoc]
      have h2 := Nat.mul_le_mul_left (q*p^k) (show 1 + 1 ≤ p by omega)
      rw [Nat.mul_add, Nat.mul_one] at h2; omega
    have hs' : J (q*p^(k+1)) k S := by
      rw [pow_succ, ← Nat.mul_assoc]; exact J.restrict p hs
    refine ⟨S ∪ {q*p^(k+1)}, J.pool ?_ hs' (J.leaf _), ?_⟩
    · intro m hm hn
      have he := Finset.mem_singleton.mp hm
      have hu := (hb m hn).2.2
      omega
    · intro m hm
      rcases Finset.mem_union.mp hm with ha | ha
      · obtain ⟨hd, hl, hu⟩ := hb m ha
        exact ⟨hd, hl, by omega⟩
      · rw [Finset.mem_singleton.mp ha]
        exact ⟨dvd_mul_right _ _, Nat.le_mul_of_pos_right _ (pow_pos (by omega) _), le_rfl⟩

lemma stationary {P : ℕ → Prop} {p d x n : ℕ} (hp : Nat.Prime p) (hf : ¬59 ∣ p)
    (free : ∀ m, P m → ¬p ∣ m) (cap : n*(p-1) ≤ x) (h : Build P d x) :
    Build (Levels p 0 P) d n := by
  intro L
  have hp1 := hp.one_lt
  have reduce : ∀ k U, W (Levels p k P) (d*p^k) n L U → ∃ V, W (Levels p 0 P) d n L V := by
    intro k
    induction k with
    | zero => intro U hu; rw [pow_zero, Nat.mul_one] at hu; exact ⟨U, hu⟩
    | succ k ih =>
      intro U hu
      have pc : 0 < p^(k+1) := pow_pos hp.pos _
      have pf : ¬59 ∣ p^(k+1) := fun hh => hf ((show Nat.Prime 59 by decide).dvd_of_dvd_pow hh)
      obtain ⟨V, hv⟩ := Build.mul pc pf h (L+U+1)
      rw [Nat.mul_comm (p^(k+1)) d] at hv
      have sep : ∀ m, Levels p (k+1) P m → (∃ z, P z ∧ m = p^(k+1)*z) → False := by
        rintro m ⟨i, z, hi, hz, rfl⟩ ⟨w, hw, he⟩
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i by omega)
        subst i; rw [pow_add, Nat.mul_assoc] at he
        have ew := Nat.eq_of_mul_eq_mul_left pc he
        apply free w hw
        rw [← ew]
        have hjp : 0 < j := by omega
        exact dvd_mul_of_dvd_left (dvd_pow_self p (Nat.ne_of_gt hjp)) z
      have hw : W (Levels p k P) (d*p^(k+1)) (n+x) L (U+V) :=
        hu.join hv sep
          (by rintro m ⟨i, z, hi, hz, he⟩; exact ⟨i, z, by omega, hz, he⟩)
          (by rintro m ⟨z, hz, he⟩; exact ⟨k+1, z, by omega, hz, he⟩)
      obtain ⟨S, hs, hb⟩ := hw
      rw [pow_succ, ← Nat.mul_assoc] at hs
      have hc : n*p ≤ n+x := by
        have eq : p = (p-1)+1 := by omega
        calc
          n*p = n*(p-1)+n := by
            conv => lhs; rw [eq]
            rw [Nat.mul_add, Nat.mul_one]
          _ ≤ n+x := by omega
      exact ih (U+V) ⟨S, J.contract hp.pos hc hs, hb⟩
  let q := 59*(L+1)
  have hq : 0 < q := by unfold q; omega
  obtain ⟨S, hs, hb⟩ := packet p q (n*q) hp1 hq
  have ht : J ((d*p^(n*q))*q) (n*q) S := by
    have hw := J.restrict d hs
    rw [Nat.mul_comm (q*p^(n*q)) d, Nat.mul_comm q (p^(n*q)), ← Nat.mul_assoc] at hw
    exact hw
  apply reduce (n*q) (q*p^(n*q))
  refine ⟨S, J.contract hq le_rfl ht, ?_⟩
  intro m hm; obtain ⟨hd, hl, hu⟩ := hb m hm
  exact ⟨hu, Or.inr ⟨dvd_trans (dvd_mul_right 59 (L+1)) hd, (show L ≤ q by unfold q; omega).trans hl⟩⟩

lemma test_sound {a b : Box} {m : ℕ} (h : test a b = true) (ha : InBox a m) (hb : InBox b m) : False := by
  unfold test at h; dsimp only at h
  obtain ⟨hd, hc, hn⟩ := of_decide_eq_true h
  obtain ⟨x, i, _, hx⟩ := ha
  obtain ⟨y, j, hy, he⟩ := hb
  apply hn
  apply (hc.pow_right j).dvd_of_dvd_mul_right
  have hm := dvd_trans hd (dvd_mul_right a.1 x)
  rw [← hx, he] at hm
  obtain ⟨v, hv⟩ := hy
  rw [hv, ← Nat.mul_assoc]; exact dvd_mul_of_dvd_left hm v

lemma merge {R T : Stock} {d x y t u : ℕ} (h : B R d x t) (g : B T d y u)
    (hs : apart R T = true := by decide) : B (R ++ T) d (x+y) (min t u) := by
  apply Build.join h g
  · rintro m ⟨_, a, ha, ha'⟩ ⟨_, b, hb, hb'⟩
    unfold apart at hs
    have hs' : (test a b || test b a) = true := List.all_eq_true.mp (List.all_eq_true.mp hs a ha) b hb
    revert hs'
    cases h₁ : test a b with
    | true => exact fun _ => test_sound h₁ ha' hb'
    | false =>
      cases h₂ : test b a with
      | true => exact fun _ => test_sound h₂ hb' ha'
      | false => intro hs'; cases hs'
  · rintro m ⟨hl, a, ha, hb⟩
    exact ⟨(min_le_left _ _).trans hl, a, List.mem_append.mpr (Or.inl ha), hb⟩
  · rintro m ⟨hl, a, ha, hb⟩
    exact ⟨(min_le_right _ _).trans hl, a, List.mem_append.mpr (Or.inr ha), hb⟩

lemma mulB (c : ℕ) {R : Stock} {d n t : ℕ} (h : B R d n t)
    (hc : 0 < c := by decide) (hf : ¬59 ∣ c := by decide) :
    B (times c R) (c*d) n (c*t) := by
  apply (Build.mul hc hf h).weaken
  rintro m ⟨z, ⟨hl, b, hb, x, i, hd, he⟩, rfl⟩
  refine ⟨Nat.mul_le_mul_left c hl, (c*b.1, b.2), List.mem_map.mpr ⟨b, hb, rfl⟩, x, i, hd, ?_⟩
  dsimp; rw [he, Nat.mul_assoc]

lemma tailB (p n : ℕ) {R : Stock} {d x t : ℕ} (h : B R d x t)
    (hp : Nat.Prime p := by decide) (hf : ¬59 ∣ p := by decide)
    (free : R.all (fun b => decide (¬p ∣ b.1 ∧ ¬p ∣ b.2)) = true := by decide)
    (cap : n*(p-1) ≤ x := by decide) : B (tower p R) d n (p*t) := by
  have hn : ∀ m, Rows R t m → ¬p ∣ m := by
    rintro m ⟨_, b, hb, z, i, hz, rfl⟩ hd
    have hf' := of_decide_eq_true (List.all_eq_true.mp free b hb)
    rcases hp.dvd_mul.mp hd with ha | ha
    · exact hf'.1 ha
    · exact hf'.2 (hp.dvd_of_dvd_pow (dvd_trans ha hz))
  apply (stationary hp hf hn cap h).weaken
  rintro m ⟨i, z, hi, ⟨hl, b, hb, w, j, hw, he⟩, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  refine ⟨Nat.mul_le_mul ?_ hl, (p*b.1, b.2*p), List.mem_map.mpr ⟨b, hb, rfl⟩, p^k*w, k+j, ?_, ?_⟩
  · rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  · dsimp; rw [mul_pow, pow_add b.2, pow_add p]
    obtain ⟨v, hv⟩ := hw
    rw [hv]; exact ⟨b.2^k*v*p^j, by ring⟩
  · dsimp; rw [he, pow_succ]; ring

lemma atom (m : ℕ) (hf : ¬59 ∣ m := by decide) : B [(m, 1)] m 1 m := by
  intro L; refine ⟨m, {m}, J.leaf m, ?_⟩
  intro z hz; rw [Finset.mem_singleton.mp hz]
  exact ⟨le_rfl, Or.inl ⟨hf, le_rfl, (m, 1), by simp, 1, 0, by simp, by simp⟩⟩

lemma seed : H 1 1 1 := by
  refine ⟨atom 1, ?_, by decide⟩
  intro L; exact ⟨0, ∅, J.empty _, by simp⟩

lemma combine {N p d x y t u : ℕ} (hp : Nat.Prime p) (hf : ¬p ∣ N)
    (h : B [(1, N)] d x t) (g : B [(p, N*p)] d y u) (hu : t ≤ u) :
    B [(1, N*p)] d (x+y) t := by
  apply Build.join h g
  · rintro m ⟨_, a, ha, z, i, hz, he⟩ ⟨_, b, hb, w, j, _, hw⟩
    simp only [List.mem_singleton] at ha hb
    subst a; subst b; simp only [Nat.one_mul] at he hw hz
    have hd : p ∣ z := by rw [← he, hw]; exact dvd_mul_right _ _
    exact hf (hp.dvd_of_dvd_pow (dvd_trans hd hz))
  · rintro m ⟨hl, a, ha, z, i, hz, he⟩
    simp only [List.mem_singleton] at ha
    subst a; refine ⟨hl, (1, N*p), by simp, z, i, ?_, he⟩
    dsimp at *; rw [mul_pow]; exact dvd_mul_of_dvd_left hz _
  · rintro m ⟨hl, a, ha, z, i, hz, he⟩
    simp only [List.mem_singleton] at ha
    subst a; refine ⟨hu.trans hl, (1, N*p), by simp, p*z, i+1, ?_, ?_⟩
    · dsimp at *; rw [pow_succ]
      obtain ⟨v, hv⟩ := hz
      rw [hv]; exact ⟨v*N, by ring⟩
    · simpa using he

lemma extend (p b : ℕ) {N d n : ℕ} (h : H N d n) (hp : Nat.Prime p := by decide)
    (hf : ¬p ∣ N := by decide) (hg : ¬59 ∣ p := by decide) :
    H (N*p) (d*p^b) ((b+1)*n+n/(p-1)) := by
  have hn := h.positive
  have shift : ∀ k : ℕ, n+k-1 = n-1+k := by intro k; omega
  have positiveSum : ∀ k : ℕ, 0 < n+k := fun k => Nat.lt_of_lt_of_le hn (Nat.le_add_right n k)
  induction b with
  | zero =>
    have f : [(1, N)].all (fun a => decide (¬p ∣ a.1 ∧ ¬p ∣ a.2)) = true := by simp [hf, hp.not_dvd_one]
    have g := tailB p (n/(p-1)) h.full hp hg f (Nat.div_mul_le_self _ _)
    simp only [tower, List.map, Nat.mul_one] at g
    simp only [pow_zero, Nat.mul_one, Nat.zero_add, Nat.one_mul]
    refine ⟨combine hp hf h.full g (by have := hp.one_lt; omega), ?_, positiveSum _⟩
    rw [shift (n/(p-1))]; exact combine hp hf h.cut g (by have := hp.one_lt; omega)
  | succ b ih =>
    have g := mulB p ih.full hp.pos hg
    simp only [times, List.map, Nat.mul_one] at g
    rw [Nat.mul_comm p (d*p^b), Nat.mul_assoc, ← pow_succ] at g
    have h₁ := Build.up (p^(b+1)) h.full
    have h₂ := Build.up (p^(b+1)) h.cut
    rw [show (b+1+1)*n+n/(p-1) = n+((b+1)*n+n/(p-1)) by ring]
    refine ⟨combine hp hf h₁ g (by have := hp.one_lt; omega), ?_, positiveSum _⟩
    rw [shift ((b+1)*n+n/(p-1))]; exact combine hp hf h₂ g (by have := hp.one_lt; omega)

lemma lower {R : Stock} {d n t u : ℕ} (h : B R d n t) (hu : u ≤ t) : B R d n u :=
  h.weaken fun _ hm => ⟨hu.trans hm.1, hm.2⟩

lemma down (d p n : ℕ) {R : Stock} {k t : ℕ} (h : B R (d*p) k t) (hp : 0 < p := by decide) (hc : n*p ≤ k := by decide) : B R d n t := Build.down hp hc h

lemma up (k : ℕ) {R : Stock} {d n t : ℕ} (h : B R d n t) : B R (d*k) n t := Build.up k h

lemma stock20 : ∃ S : Finset ℕ, (∀ m ∈ S, 20 ≤ m) ∧ J 1 1 S := by
  have a4 := extend 2 2 seed
  have a8 := extend 2 3 seed
  have a16 := extend 2 4 seed
  have f12 := extend 3 1 a4
  have f24 := extend 3 1 a8
  have f288 := extend 3 2 (extend 2 5 seed)
  have c11 := extend 5 0 (extend 3 0 a16)
  have r11 := down 16 11 1 (merge (mulB 11 c11.cut) (mulB 11 (tailB 11 1 c11.full)))
  have c13 := extend 11 0 (extend 5 0 f12)
  have r13 := down 12 13 1 (merge (mulB 13 c13.cut) (mulB 13 (tailB 13 1 c13.full)))
  have c17 := extend 13 0 (extend 11 0 (extend 7 0 (extend 5 0 f24)))
  have c19 := extend 17 0 c17
  have r17 := down 24 17 1 (merge (mulB 17 c17.cut) (mulB 17 (tailB 17 1 c17.full)))
  have r19 := down 24 19 1 (merge (mulB 19 c19.cut) (mulB 19 (tailB 19 1 c19.full)))
  have c23 := extend 19 0 (extend 17 0 (extend 13 0 (extend 11 0 (extend 7 0 (extend 5 0 (extend 3 2 a4))))))
  have r23 := tailB 23 1 c23.full
  have c29 := extend 23 0 (extend 19 0 (extend 17 0 (extend 13 0 (extend 11 0 (extend 7 0 (extend 5 1 f12))))))
  have r29 := tailB 29 1 c29.full
  have r31 := tailB 31 1 (extend 29 0 c29).full
  have c37 := extend 31 0 (extend 29 0 (extend 23 0 (extend 19 0 (extend 17 0 (extend 13 0 (extend 11 0 (extend 7 0 (extend 5 0 (extend 3 2 a16)))))))))
  have c41 := extend 37 0 c37
  have r37 := tailB 37 1 c37.full
  have r41 := tailB 41 1 c41.full
  have r43 := tailB 43 1 (extend 41 0 c41).full
  have c47 := extend 43 0 (extend 41 0 (extend 37 0 (extend 31 0 (extend 29 0 (extend 23 0 (extend 19 0 (extend 17 0 (extend 13 0 (extend 11 0 (extend 7 0 (extend 5 0 f288)))))))))))
  have high144 := down 144 2 1 (merge (tailB 47 1 c47.full) (tailB 53 1 (extend 47 0 c47).full))
  have high36 := down 36 4 1 (merge (merge r37 r41) (merge r43 high144))
  have s16 := mulB 16 (tailB 2 1 (atom 1))
  have s12 := mulB 12 (tailB 2 1 (atom 1))
  have s36 := merge (atom 36) (mulB 36 (tailB 2 1 (atom 1)))
  have s27 := mulB 9 (tailB 3 2 a4.full)
  have two12 := down 12 3 2 (merge (merge s36 s27) (merge r23 high36))
  have five20a := merge (atom 20) (mulB 20 (tailB 2 1 (atom 1)))
  have five20b := down 20 3 1 (merge (up 2 (atom 30)) (merge (atom 60) (mulB 60 (tailB 2 1 (atom 1)))))
  have five20c := mulB 5 (tailB 5 1 a4.full)
  have five20d := mulB 5 (tailB 7 1 (extend 3 0 a4).full)
  have five4 := down 4 5 1 (merge (merge five20a five20b) (merge five20c five20d))
  have five12 := down 12 5 1 (merge (merge (mulB 15 (tailB 3 2 a4.full)) (mulB 15 (tailB 5 1 a4.full))) (merge r29 r31))
  have low4 := merge (up 4 (atom 1)) (merge (up 2 (atom 2)) (atom 4))
  have low12 := merge (up 3 low4) (mulB 3 low4)
  have seven84a := mulB 7 (tailB 7 1 low12)
  have seven84b := mulB 21 (tailB 3 2 a4.full)
  have seven84c := merge (up 3 (atom 28)) (up 4 (atom 21))
  have seven84d := merge (up 2 (atom 42)) (atom 84)
  have seven12 := down 12 7 1 (merge (merge seven84a seven84b) (merge seven84c seven84d))
  have top8 := merge (atom 8) (mulB 8 (tailB 2 1 (atom 1)))
  have top24a := merge (up 3 top8) (mulB 3 top8)
  have top24 := merge top24a (mulB 3 (tailB 3 2 (up 2 a4.full)))
  have seven168a := mulB 7 (tailB 7 1 top24)
  have seven168b := mulB 7 (tailB 11 1 f24.full)
  have seven168c := mulB 7 (tailB 13 1 f24.full)
  have seven168d := mulB 7 top24a
  have seven24 := down 24 7 1 (merge (merge seven168a seven168b) (merge seven168c seven168d))
  have six12 := merge (merge two12 s12) (merge five12 (merge seven12 r13))
  have first2 := down 2 3 1 (down 6 2 3 six12)
  have second8 := down 8 3 1 (merge seven24 (merge r17 r19))
  have first8 := down 8 2 1 (merge s16 r11)
  have second4 := down 4 2 1 (merge first8 second8)
  have second2 := down 2 2 1 (merge five4 second4)
  have root := down 1 2 1 (merge first2 second2)
  have root' := lower (u := 20) root (by decide)
  obtain ⟨U, S, hs, hb⟩ := root' 20
  refine ⟨S, ?_, hs⟩
  intro m hm
  rcases (hb m hm).2 with ⟨_, hr⟩ | ⟨_, hr⟩
  · exact hr.1
  · exact hr

lemma realizeRoot {M : ℕ} {S : Finset ℕ} (hM : 1 < M) (hS : ∀ m ∈ S, M ≤ m) (h : A 1 1 S) :
    ∃ C : Finset (ℤ × ℕ), IsDistinctCoveringSystem C M := by
  obtain ⟨r, hr⟩ := h (fun _ => 0)
  let C : Finset (ℤ × ℕ) := S.image (fun m => (r m, m))
  have cov : ∀ z : ℤ, ∃ p ∈ C, (p.2 : ℤ) ∣ (z - p.1) := by
    intro z; obtain ⟨m, hm, he⟩ := hr 0 (by decide) z
    refine ⟨(r m, m), Finset.mem_image.mpr ⟨m, hm, rfl⟩, ?_⟩
    simpa using he
  obtain ⟨p, hp, _⟩ := cov 0
  refine ⟨C, ⟨p, hp⟩, ?_, ?_, cov⟩
  · intro u hu; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨hS m hm, Nat.lt_of_lt_of_le hM (hS m hm)⟩
  · intro u hu v hv hne he
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hv
    change m = n at he
    subst n; exact hne rfl

end Stage3Shunt

theorem distinct_covering_min_modulus_record :
    ∃ (m_rec : ℕ) (C : Finset (ℤ × ℕ)),
      20 ≤ m_rec ∧ IsDistinctCoveringSystem C m_rec := by
  obtain ⟨S, hS, hJ⟩ := Stage3Shunt.stock20
  obtain ⟨C, hC⟩ := Stage3Shunt.realizeRoot (M := 20) (by decide) hS (Stage3Shunt.sound hJ)
  exact ⟨20, C, Nat.le_refl 20, hC⟩
