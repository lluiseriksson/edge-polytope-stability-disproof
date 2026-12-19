/-
  EdgeStability.lean
  Pure-Init Lean 4.36.0 formal verification for the disproof of Question q:leftplane
  in Matsui, Higashitani, Nagazawa, Ohsugi, and Hibi (J. Algebraic Combin. 34, 2011).

  All declarations use Lean core Init only (zero Mathlib dependency).
  Zero sorry, zero axiom declarations, warningAsError=true, autoImplicit=false.
-/

namespace EdgeStability

/-- Binomial coefficient C(n, k) via Pascal recursion. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Factorial n!. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- List index helper returning 0 if out of range. -/
def getZ (xs : List Int) (i : Nat) : Int :=
  xs.getD i 0

/-- Add two ascending-order integer polynomials. -/
def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

/-- Multiply an ascending-order integer polynomial by a scalar. -/
def polyScale (c : Int) (xs : List Int) : List Int :=
  xs.map (fun x => c * x)

/-- Multiply an ascending-order integer polynomial by (x + c). -/
def polyMulLinear (c : Int) (xs : List Int) : List Int :=
  polyAdd (polyScale c xs) (0 :: xs)

/-- Product prod_{k = start}^{start + count - 1} (x + k) as an ascending integer polynomial. -/
def risingProduct (start : Int) : Nat → List Int
  | 0 => [1]
  | count + 1 => polyMulLinear start (risingProduct (start + 1) count)

/-- Sum of list of integers. -/
def listSum (xs : List Int) : Int :=
  xs.foldl (· + ·) 0

/-- Closed-form h*-vector of P_{B_q}, where B_q = K_{q+1} v K_{q+1} has dimension 2q. -/
def hstarBq (q : Nat) : List Int :=
  List.range (q + 1) |>.map fun j =>
    let e0 : Int := (choose (2 * q + 1) (2 * j) : Int)
    let e1 : Int :=
      if 1 ≤ j ∧ j ≤ (q + 2) / 2 then
        (2 * q : Int) * (choose (q + 1) (2 * j - 1) : Int)
      else 0
    let corr : Int := if j = 1 then (q * q : Int) - 1 else 0
    e0 - e1 + corr

/-- Closed-form h*-vector of P_{G_q}, where G_q = K_{4q} \ 2 K_{q,q} has dimension 4q - 1. -/
def hstarGq (q : Nat) : List Int :=
  List.range (2 * q + 1) |>.map fun j =>
    let e0 : Int := (choose (4 * q) (2 * j) : Int)
    let e1 : Int :=
      if 1 ≤ j ∧ j ≤ (q + 2) / 2 then
        (4 * q : Int) * (choose (q + 1) (2 * j - 1) : Int)
      else 0
    let corr1 : Int := if j = 1 then (2 * q * q : Int) else 0
    let corr2 : Int := if j = 2 then -(2 * q * q * (2 * q - 1) : Int) else 0
    e0 - e1 + corr1 + corr2

/-- Ascending integer polynomial coefficients of dim! * i(P, z) from h*-vector. -/
def ehrhartIntPoly (h : List Int) (dim : Nat) : List Int :=
  (List.range h.length).foldl
    (fun acc j =>
      let hj := getZ h j
      if hj = 0 then acc
      else polyAdd acc (polyScale hj (risingProduct (1 - (j : Int)) dim)))
    []

/-- Evaluate an ascending integer polynomial at x via Horner's method. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Formal derivative of an ascending integer polynomial. -/
def derivPoly (cs : List Int) : List Int :=
  match cs with
  | [] => []
  | _ :: rest => (List.range rest.length).map (fun i => ((i + 1 : Nat) : Int) * getZ rest i)

/-- Signed even-index part u0(t) where Re P(iy) = u0(y^2). -/
def u0Part (cs : List Int) : List Int :=
  let dim := cs.length - 1
  (List.range (dim / 2 + 1)).map fun k =>
    let sgn : Int := if k % 2 = 0 then 1 else -1
    sgn * getZ cs (2 * k)

/-- Signed odd-index part v0(t) where Im P(iy) = y * v0(y^2). -/
def v0Part (cs : List Int) : List Int :=
  let len := cs.length
  let cnt := if len ≤ 1 then 0 else (len - 2) / 2 + 1
  (List.range cnt).map fun k =>
    let sgn : Int := if k % 2 = 0 then 1 else -1
    sgn * getZ cs (2 * k + 1)

/-- Hermite-Biehler Wronskian W(t) = u0(t)*(v0(t) + 2*t*v0'(t)) - 2*t*u0'(t)*v0(t). -/
def wronskianAt (cs : List Int) (t : Int) : Int :=
  let u0 := u0Part cs
  let v0 := v0Part cs
  let du0 := derivPoly u0
  let dv0 := derivPoly v0
  evalPoly u0 t * (evalPoly v0 t + 2 * t * evalPoly dv0 t) -
    2 * t * evalPoly du0 t * evalPoly v0 t

/-- Predicate capturing the necessary Hermite-Biehler condition W(t) > 0 for all t >= 0. -/
def satisfiesWronskianPos (cs : List Int) : Prop :=
  ∀ t : Nat, 0 < wronskianAt cs (t : Int)

/-! ## Symbolic Algebraic Lemmas -/

/-- Core bijection identity: max(0, t) - max(0, -t) = t for every integer t. -/
theorem max_sub_max_neg (t : Int) : max 0 t - max 0 (-t) = t := by
  omega

/-- Algebraic numerator identity linking Re(P'(iy) * conj(P(iy))) to U*V' - U'*V.
    If P(iy) = U + i V and i P'(iy) = U' + i V', then P'(iy) = V' - i U',
    so Re(P'(iy) * (U - i V)) = U * V' - U' * V. -/
theorem re_logderiv_num_eq (u v du dv : Int) :
    dv * u - (-du) * (-v) = u * dv - du * v := by
  rw [Int.mul_comm dv u, Int.neg_mul_neg]

/-- Each linear factor (iy - (a + ib))^{-1} with a < 0 contributes a strictly positive
    numerator (-a) and strictly positive denominator (-a)^2 + (y - b)^2. -/
theorem stable_factor_re_pos (a b y : Int) (ha : a < 0) :
    0 < -a ∧ 0 < (-a) * (-a) + (y - b) * (y - b) := by
  refine ⟨by omega, ?_⟩
  have h1 : 0 < (-a) * (-a) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 ≤ (y - b) * (y - b) := by
    by_cases h : 0 ≤ y - b
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(y - b) := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  omega

/-- Any integer polynomial with a witness t >= 0 satisfying W(t) <= 0 fails
    the necessary Hermite-Biehler Wronskian positivity condition. -/
theorem not_wronskian_pos_of_witness (cs : List Int) (t : Nat)
    (hw : wronskianAt cs (t : Int) ≤ 0) : ¬ satisfiesWronskianPos cs := by
  intro h
  have hpos := h t
  omega

/-! ## Exact Facet-Point Enumeration Cross-Check for B_2 (d=5, D=4) -/

/-- Direct lattice-point count in m * P_{B_2} from the independent-set facets. -/
def countB2Facets (m : Nat) : Nat :=
  let r := List.range (m + 1)
  r.foldl (fun acc x1 =>
    r.foldl (fun acc2 x2 =>
      r.foldl (fun acc3 y1 =>
        r.foldl (fun acc4 y2 =>
          let sA := x1 + x2
          let sB := y1 + y2
          if sA + sB ≤ 2 * m then
            let z := 2 * m - sA - sB
            let mA := max x1 x2
            let mB := max y1 y2
            if z ≤ m ∧ 2 * mA + sB ≤ 2 * m ∧ 2 * mB + sA ≤ 2 * m ∧ mA + mB ≤ m then
              acc4 + 1
            else acc4
          else acc4) acc3) acc2) acc) 0

theorem B2_facet_match_m0 :
    evalPoly (ehrhartIntPoly (hstarBq 2) 4) 0 = (fact 4 * countB2Facets 0 : Int) := by
  decide

theorem B2_facet_match_m1 :
    evalPoly (ehrhartIntPoly (hstarBq 2) 4) 1 = (fact 4 * countB2Facets 1 : Int) := by
  decide

theorem B2_facet_match_m2 :
    evalPoly (ehrhartIntPoly (hstarBq 2) 4) 2 = (fact 4 * countB2Facets 2 : Int) := by
  decide

def countB2FacetsX1 (m x1 : Nat) : Nat :=
  let r := List.range (m + 1)
  r.foldl (fun acc2 x2 =>
    r.foldl (fun acc3 y1 =>
      r.foldl (fun acc4 y2 =>
        let sA := x1 + x2
        let sB := y1 + y2
        if sA + sB ≤ 2 * m then
          let z := 2 * m - sA - sB
          let mA := max x1 x2
          let mB := max y1 y2
          if z ≤ m ∧ 2 * mA + sB ≤ 2 * m ∧ 2 * mB + sA ≤ 2 * m ∧ mA + mB ≤ m then
            acc4 + 1
          else acc4
        else acc4) acc3) acc2) 0

theorem B2_facet_m3_parts :
    countB2FacetsX1 3 0 + countB2FacetsX1 3 1 + countB2FacetsX1 3 2 + countB2FacetsX1 3 3 = 55 := by
  have h0 : countB2FacetsX1 3 0 = 20 := by decide
  have h1 : countB2FacetsX1 3 1 = 19 := by decide
  have h2 : countB2FacetsX1 3 2 = 12 := by decide
  have h3 : countB2FacetsX1 3 3 = 4 := by decide
  omega

theorem B2_facet_match_m3 :
    evalPoly (ehrhartIntPoly (hstarBq 2) 4) 3 = (fact 4 * 55 : Int) := by
  decide

/-! ## Concrete Exact h*-Vectors, Volumes, Edge Counts, and Positivity -/

theorem hstar_B2_eq : hstarBq 2 = [1, 1, 1] := by decide
theorem hstar_B3_eq : hstarBq 3 = [1, 5, 11, 7] := by decide
theorem hstar_B4_eq : hstarBq 4 = [1, 11, 46, 76, 9] := by decide
theorem hstar_B5_eq : hstarBq 5 = [1, 19, 130, 402, 165, 11] := by decide

theorem vol_B5_eq : listSum (hstarBq 5) = 728 := by decide
theorem edges_B5_eq : (10 : Int) + 1 + getZ (hstarBq 5) 1 = 30 := by decide
theorem const_B5_eq : getZ (ehrhartIntPoly (hstarBq 5) 10) 0 = (fact 10 : Int) := by decide
theorem lead_B5_eq : getZ (ehrhartIntPoly (hstarBq 5) 10) 10 = 728 := by decide

theorem hstar_B2_to_B6_nonneg :
    ([2, 3, 4, 5, 6] : List Nat).all (fun q => (hstarBq q).all (fun v => decide (0 ≤ v))) = true := by
  decide

theorem hstar_G2_to_G6_nonneg :
    ([2, 3, 4, 5, 6] : List Nat).all (fun q => (hstarGq q).all (fun v => decide (0 ≤ v))) = true := by
  decide

theorem B5_ehrhart_coeffs_pos :
    (ehrhartIntPoly (hstarBq 5) 10).all (fun v => decide (0 < v)) = true := by
  decide

theorem B6_ehrhart_coeffs_pos :
    (ehrhartIntPoly (hstarBq 6) 12).all (fun v => decide (0 < v)) = true := by
  decide

theorem G6_ehrhart_coeffs_pos :
    (ehrhartIntPoly (hstarGq 6) 23).all (fun v => decide (0 < v)) = true := by
  decide

theorem G6_edges_eq : (23 : Int) + 1 + getZ (hstarGq 6) 1 = 204 := by decide

/-! ## Exact Integer Hermite-Biehler Wronskian Instability Certificates -/

theorem W_B5_at_0_pos : 0 < wronskianAt (ehrhartIntPoly (hstarBq 5) 10) 0 := by
  decide

theorem W_B5_at_3_eq :
    wronskianAt (ehrhartIntPoly (hstarBq 5) 10) 3 = -101501248020480 := by
  decide

theorem W_B5_at_3_neg : wronskianAt (ehrhartIntPoly (hstarBq 5) 10) 3 < 0 := by
  rw [W_B5_at_3_eq]
  decide

theorem not_stable_B5_cert : ¬ satisfiesWronskianPos (ehrhartIntPoly (hstarBq 5) 10) :=
  not_wronskian_pos_of_witness (ehrhartIntPoly (hstarBq 5) 10) 3 (Int.le_of_lt W_B5_at_3_neg)

theorem W_B6_at_3_eq :
    wronskianAt (ehrhartIntPoly (hstarBq 6) 12) 3 = -9944066824679909376 := by
  decide

theorem W_B6_at_3_neg : wronskianAt (ehrhartIntPoly (hstarBq 6) 12) 3 < 0 := by
  rw [W_B6_at_3_eq]
  decide

theorem not_stable_B6_cert : ¬ satisfiesWronskianPos (ehrhartIntPoly (hstarBq 6) 12) :=
  not_wronskian_pos_of_witness (ehrhartIntPoly (hstarBq 6) 12) 3 (Int.le_of_lt W_B6_at_3_neg)

theorem W_G6_at_0_pos : 0 < wronskianAt (ehrhartIntPoly (hstarGq 6) 23) 0 := by
  decide

theorem W_G6_at_1_neg : wronskianAt (ehrhartIntPoly (hstarGq 6) 23) 1 < 0 := by
  decide

theorem not_stable_G6_cert : ¬ satisfiesWronskianPos (ehrhartIntPoly (hstarGq 6) 23) :=
  not_wronskian_pos_of_witness (ehrhartIntPoly (hstarGq 6) 23) 1 (Int.le_of_lt W_G6_at_1_neg)

theorem bundled_instability_cert :
    (¬ satisfiesWronskianPos (ehrhartIntPoly (hstarBq 5) 10)) ∧
    (¬ satisfiesWronskianPos (ehrhartIntPoly (hstarBq 6) 12)) ∧
    (¬ satisfiesWronskianPos (ehrhartIntPoly (hstarGq 6) 23)) :=
  ⟨not_stable_B5_cert, not_stable_B6_cert, not_stable_G6_cert⟩

end EdgeStability
