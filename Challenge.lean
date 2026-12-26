module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic

@[expose] public section

def IsDistinctCoveringSystem (C : Finset (ℤ × ℕ)) (m_min : ℕ) : Prop :=
  C.Nonempty ∧
  (∀ p ∈ C, m_min ≤ p.2 ∧ 1 < p.2) ∧
  (∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.2 ≠ q.2) ∧
  (∀ z : ℤ, ∃ p ∈ C, (p.2 : ℤ) ∣ (z - p.1))

namespace Stage3Shunt

def A (d n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a : ℕ → ℤ, ∃ r : ℕ → ℤ, ∀ i : ℕ, i < n → ∀ t : ℤ,
    ∃ m ∈ S, (m : ℤ) ∣ (a i + (d : ℤ) * t - r m)

inductive J : ℕ → ℕ → Finset ℕ → Prop where
  | empty (d : ℕ) : J d 0 ∅
  | leaf (m : ℕ) : J m 1 {m}
  | restrict {d n : ℕ} {S : Finset ℕ} (k : ℕ) (h : J d n S) : J (d*k) n S
  | pool {d x y : ℕ} {S T : Finset ℕ} (sep : ∀ m ∈ T, m ∉ S)
      (hs : J d x S) (ht : J d y T) : J d (x+y) (S ∪ T)
  | contract {d p n k : ℕ} {S : Finset ℕ} (hp : 0 < p) (capacity : n*p ≤ k)
      (h : J (d*p) k S) : J d n S

def OK (P : ℕ → Prop) (L m : ℕ) : Prop := (¬59 ∣ m ∧ P m) ∨ (59 ∣ m ∧ L ≤ m)

def W (P : ℕ → Prop) (d n L U : ℕ) : Prop := ∃ S, J d n S ∧ ∀ m ∈ S, m ≤ U ∧ OK P L m

def Build (P : ℕ → Prop) (d n : ℕ) : Prop := ∀ L, ∃ U, W P d n L U

def Levels (p k : ℕ) (P : ℕ → Prop) (m : ℕ) : Prop := ∃ i x, k < i ∧ P x ∧ m = p^i*x

abbrev Box := ℕ × ℕ

abbrev Stock := List Box

def InBox (b : Box) (m : ℕ) : Prop := ∃ z i : ℕ, z ∣ b.2^i ∧ m = b.1*z

def Rows (R : Stock) (t m : ℕ) : Prop := t ≤ m ∧ ∃ b ∈ R, InBox b m

abbrev B (R : Stock) (d n : ℕ) (t : ℕ := 1) := Build (Rows R t) d n

def test (a b : Box) : Bool :=
  let k := a.1 / Nat.gcd a.1 (b.2^6)
  decide (k ∣ a.1 ∧ Nat.Coprime k b.2 ∧ ¬k ∣ b.1)

def apart (R T : Stock) : Bool := R.all fun a => T.all fun b => test a b || test b a

def times (c : ℕ) (R : Stock) : Stock := R.map fun b => (c*b.1, b.2)

def tower (p : ℕ) (R : Stock) : Stock := R.map fun b => (p*b.1, b.2*p)

structure H (N d n : ℕ) : Prop where
  full : B [(1, N)] d n
  cut : B [(1, N)] d (n-1) 2
  positive : 0 < n

end Stage3Shunt

theorem distinct_covering_min_modulus_record :
    ∃ (m_rec : ℕ) (C : Finset (ℤ × ℕ)),
      20 ≤ m_rec ∧ IsDistinctCoveringSystem C m_rec := by
  sorry
