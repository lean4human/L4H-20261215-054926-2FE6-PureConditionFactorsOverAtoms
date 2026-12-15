import Mathlib

def rigidityMatrix {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    Matrix {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} (Fin n × Fin d) ℝ :=
  fun e z =>
    if z.1 = e.val.1 then p e.val.1 z.2 - p e.val.2 z.2
    else if z.1 = e.val.2 then p e.val.2 z.2 - p e.val.1 z.2
    else 0

def rankRigid {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) : Prop :=
  (rigidityMatrix G p).rank = d * n - Nat.choose (d + 1) 2

def genericPlacement {n d : ℕ} (p : Fin n → Fin d → ℝ) :=
  AlgebraicIndependent ℚ (fun z : Fin n × Fin d => p z.1 z.2)

def minimalRigid {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.edgeSet.ncard = d*n - Nat.choose (d+1) 2 ∧
  ∀ p : Fin n → Fin d → ℝ, genericPlacement p → rankRigid G p

abbrev Bar (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}

abbrev TiedRow {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} ⊕ Bar d

noncomputable def tiedDet {n d : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin d ↪ Fin n) (ord : Fin n × Fin d ≃ TiedRow d G)
    (p : Fin n → Fin d → ℝ) (x : Bar d → Fin d → ℝ) : ℝ :=
  Matrix.det (fun i z : Fin n × Fin d =>
    match ord i with
    | .inl e => rigidityMatrix G p e z
    | .inr b => if z.1 = a b.val.1 then p z.1 z.2 - x b z.2 else 0)

def fills {V : Type} (r : ℕ) (G H : SimpleGraph V) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
    ∃ S : Finset V, S.card = r ∧ x ∈ S ∧ y ∈ S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v

def minimalSat {V : Type} [Fintype V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  Relation.ReflTransGen (fills r) G ⊤ ∧
    G.edgeSet.ncard = (r-2)*Fintype.card V - Nat.choose (r-1) 2

def missing {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Set (Sym2 (Fin n)) :=
  {e | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y ∧ e = s(x,y)}

def attachEdges {n : ℕ} (G : SimpleGraph (Fin n)) (F : Set (Sym2 (Fin n))) :
    SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ s(x,y) ∈ F)
  symm := by
    constructor
    intro x y h
    rw [Sym2.eq_swap]
    exact ⟨h.1.symm, h.2.imp_left (fun hxy => hxy.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def minimalOn {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :=
  minimalSat r (G.induce (W : Set (Fin n)))

inductive Leaves {n : ℕ} (r : ℕ) :
    SimpleGraph (Fin n) → Finset (Fin n) → Multiset (Finset (Fin n)) → Prop where
  | leaf {G W} (size : W.card = r-1) (good : minimalOn r G W) : Leaves r G W {W}
  | split {G : SimpleGraph (Fin n)} {W U V S : Finset (Fin n)}
      {F : Set (Sym2 (Fin n))} {L M : Multiset (Finset (Fin n))}
      (good : minimalOn r G W) (sep : S.card = r-2)
      (cover : U ∪ V = W) (meet : U ∩ V = S)
      (left : (U \ S).Nonempty) (right : (V \ S).Nonempty)
      (apart : ∀ u ∈ U \ S, ∀ v ∈ V \ S, ¬ G.Adj u v)
      (edges : F ⊆ missing G S)
      (first : Leaves r (attachEdges G F) U L)
      (second : Leaves r (attachEdges G (missing G S \ F)) V M) :
      Leaves r G W (L + M)

noncomputable def bracketValue {n d : ℕ} (p : Fin n → Fin d → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  if h : A.card = d+1 then
    Matrix.det (fun i j : Fin (d+1) =>
      Fin.lastCases 1 (fun k : Fin d => p (A.orderEmbOfFin h j) k) i)
  else 0

def pureOf {n d : ℕ} (G : SimpleGraph (Fin n)) (P : (Fin n → Fin d → ℝ) → ℝ) : Prop :=
  ∃ (a : Fin d ↪ Fin n) (g : Fin n × Fin d ≃ TiedRow d G)
    (h : Fin d × Fin d ≃ TiedRow d (⊤ : SimpleGraph (Fin d))) (s : ℝ),
    (s = 1 ∨ s = -1) ∧ ∀ p x, tiedDet G a g p x =
      s * tiedDet ⊤ (Function.Embedding.refl (Fin d)) h (p ∘ a) x * P p

def wishpool_target_prop : Prop :=
  ∀ d n : ℕ, 2 ≤ d → d+1 ≤ n → ∀ G : SimpleGraph (Fin n),
    minimalSat (d+2) G → ∀ L, Leaves (d+2) G Finset.univ L →
    pureOf (d := d) G (fun p => ∏ A ∈ L.toFinset, bracketValue p A)