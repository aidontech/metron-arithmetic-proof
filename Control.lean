/-
  Nucleo196.lean — núcleo da prova formal do T1 (§196), escrito à mão. Lean 4.35.0, só o núcleo (sem Mathlib).
  Camada abstracta de transporte em cascata sobre funções Nat → Bool, ligada aos lemas BitVec do núcleo do Lean.
  O ficheiro gerado (`Prova196.lean`) começa por este texto e acrescenta as leis congeladas e os lemas por lei.
-/
namespace P196

/-- transporte que entra no bit t da soma a + b + c (bits dados por funções) -/
def rc (a b : Nat → Bool) (c : Bool) : Nat → Bool
  | 0 => c
  | t + 1 => Bool.atLeastTwo (a t) (b t) (rc a b c t)

/-- bit t da soma a + b + c -/
def sb (a b : Nat → Bool) (c : Bool) (t : Nat) : Bool := a t ^^ (b t ^^ rc a b c t)

theorem rc_zero (a b : Nat → Bool) (c : Bool) : rc a b c 0 = c := rfl

theorem rc_succ (a b : Nat → Bool) (c : Bool) (t : Nat) :
    rc a b c (t + 1) = Bool.atLeastTwo (a t) (b t) (rc a b c t) := rfl

/-- o transporte só lê os bits abaixo de t -/
theorem rc_congr (a b a' b' : Nat → Bool) (c : Bool) (t : Nat)
    (h : ∀ u, u < t → a u = a' u ∧ b u = b' u) : rc a b c t = rc a' b' c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rc_succ, rc_succ, (h t (by omega)).1, (h t (by omega)).2, ih (fun u hu => h u (by omega))]

theorem carry_eq_rc {w : Nat} (x y : BitVec w) (c : Bool) (t : Nat) :
    BitVec.carry t x y c = rc x.getLsbD y.getLsbD c t := by
  induction t with
  | zero => simp [rc]
  | succ t ih => rw [BitVec.carry_succ, ih, rc_succ]

/-- soma de BitVec = cascata abstracta -/
theorem add_bit {w : Nat} (x y : BitVec w) {i : Nat} (hi : i < w) :
    (x + y).getLsbD i = sb x.getLsbD y.getLsbD false i := by
  rw [BitVec.getLsbD_add hi, carry_eq_rc]; rfl

/-- o transporte de x + ¬y + 1 lido com ¬y bit a bit (abaixo de w) -/
theorem rc_not {w : Nat} (x y : BitVec w) (c : Bool) {t : Nat} (ht : t ≤ w) :
    rc x.getLsbD (~~~y).getLsbD c t = rc x.getLsbD (fun u => !y.getLsbD u) c t := by
  apply rc_congr
  intro u hu
  refine ⟨rfl, ?_⟩
  rw [BitVec.getLsbD_not]
  simp [show u < w by omega]

/-- subtracção de BitVec = cascata abstracta sobre x, ¬y, transporte inicial 1 -/
theorem sub_bit {w : Nat} (x y : BitVec w) {i : Nat} (hi : i < w) :
    (x - y).getLsbD i = sb x.getLsbD (fun u => !y.getLsbD u) true i := by
  have hw : 0 < w := by omega
  have h1 : (1#w) = BitVec.setWidth w (BitVec.ofBool true) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hs : x - y = x + ~~~y + BitVec.setWidth w (BitVec.ofBool true) := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc, h1]
  rw [hs, BitVec.getLsbD_add_add_bool hi, carry_eq_rc, rc_not x y true (by omega), BitVec.getLsbD_not]
  simp [sb, hi]

/-- x <ᵤ y = ¬(transporte final de x + ¬y + 1) -/
theorem ult_rc {w : Nat} (x y : BitVec w) :
    x.ult y = !rc x.getLsbD (fun u => !y.getLsbD u) true w := by
  rw [BitVec.ult_eq_not_carry, carry_eq_rc, rc_not x y true (Nat.le_refl w)]

/-- x <ₛ y = (msb x = msb y) ⊕ (transporte final de x + ¬y + 1) -/
theorem slt_rc {w : Nat} (x y : BitVec w) :
    x.slt y = ((x.getLsbD (w - 1) == y.getLsbD (w - 1)).xor (rc x.getLsbD (fun u => !y.getLsbD u) true w)) := by
  rw [BitVec.slt_eq_not_carry, carry_eq_rc, rc_not x y true (Nat.le_refl w),
      BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]


/-- o compositor: o bit j é a lei j aplicada aos bits já compostos abaixo de j -/
def comp (L : Nat → (Nat → Bool) → Bool) (j : Nat) : Bool :=
  L j (fun t => if _h : t < j then comp L t else false)
termination_by j

/-- se cada lei só lê abaixo de j e dá o bit j da semântica S quando lê S, a composição é S em todo o j -/
theorem comp_ok (L : Nat → (Nat → Bool) → Bool) (S : Nat → Bool)
    (loc : ∀ j s s', (∀ t, t < j → s t = s' t) → L j s = L j s')
    (cel : ∀ j, L j S = S j) : ∀ j, comp L j = S j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    rw [comp, loc j _ S (fun t ht => by simp [ht, ih t ht]), cel]

/-! ### multiplicação: produtos parciais e encadeamento das etapas -/

/-- produto parcial da etapa i no bit t: b ∧ (t ≥ i) ∧ a(t − i)  (= bit t de `if b then x <<< i else 0`) -/
def pp (i : Nat) (a : Nat → Bool) (b : Bool) (t : Nat) : Bool := b && !decide (t < i) && a (t - i)

theorem sb_congr (a b a' b' : Nat → Bool) (c : Bool) (t : Nat)
    (h : ∀ u, u ≤ t → a u = a' u ∧ b u = b' u) : sb a b c t = sb a' b' c t := by
  unfold sb
  rw [(h t (Nat.le_refl t)).1, (h t (Nat.le_refl t)).2, rc_congr a b a' b' c t (fun u hu => h u (by omega))]

/-- abaixo da etapa não há transporte: os produtos parciais são 0 -/
theorem rc_pp_low (acc a : Nat → Bool) (b : Bool) (i : Nat) : ∀ t, t ≤ i → rc acc (pp i a b) false t = false := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [rc_succ, ih (by omega)]
    simp [pp, show t < i by omega]

/-- com b = 0 o produto parcial é todo zero e não há transporte em posição nenhuma -/
theorem rc_pp_bfalse (acc a : Nat → Bool) (i : Nat) : ∀ t, rc acc (pp i a false) false t = false := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [rc_succ, ih]; simp [pp]

theorem sb_pp_low (acc a : Nat → Bool) (b : Bool) (i j : Nat) (hj : j < i) : sb acc (pp i a b) false j = acc j := by
  simp [sb, pp, rc_pp_low acc a b i j (by omega), hj]

/-- uma etapa de BitVec = cascata abstracta com o produto parcial -/
theorem stage_bit {w : Nat} (A x : BitVec w) (b : Bool) (i t : Nat) (ht : t < w) :
    (A + (if b then x <<< i else 0)).getLsbD t = sb A.getLsbD (pp i x.getLsbD b) false t := by
  rw [add_bit _ _ ht]
  apply sb_congr
  intro u hu
  refine ⟨rfl, ?_⟩
  cases b
  · simp [pp]
  · by_cases hui : u < i
    · simp [pp, BitVec.getLsbD_shiftLeft, hui]
    · simp [pp, BitVec.getLsbD_shiftLeft, hui, show u < w by omega]
      exact (BitVec.getLsbD_eq_getElem (by omega)).symm

/-- o acumulador depois das etapas 0 … i − 1, com o compositor de cada etapa dado por L -/
def accs (L : Nat → (Nat → Bool) → Nat → (Nat → Bool) → Bool) : Nat → (Nat → Bool)
  | 0 => fun _ => false
  | i + 1 => comp (L i (accs L i))

theorem mult_ok (L : Nat → (Nat → Bool) → Nat → (Nat → Bool) → Bool) {w : Nat} (x y : BitVec w)
    (loc : ∀ i acc j s s', (∀ t, t < j → s t = s' t) → L i acc j s = L i acc j s')
    (cel : ∀ i acc j, L i acc j (sb acc (pp i x.getLsbD (y.getLsbD i)) false)
                        = sb acc (pp i x.getLsbD (y.getLsbD i)) false j) :
    ∀ t, t < w → accs L w t = (x * y).getLsbD t := by
  have etapa : ∀ i acc t, comp (L i acc) t = sb acc (pp i x.getLsbD (y.getLsbD i)) false t :=
    fun i acc t => comp_ok _ _ (loc i acc) (cel i acc) t
  -- depois da etapa i, o acumulador é mulRec x y i (nos bits < w)
  have passo : ∀ i, ∀ t, t < w → accs L (i + 1) t = (BitVec.mulRec x y i).getLsbD t := by
    intro i
    induction i with
    | zero =>
      intro t ht
      show comp (L 0 (fun _ => false)) t = _
      rw [etapa, BitVec.mulRec_zero_eq]
      have h0 : sb (fun _ => false) (pp 0 x.getLsbD (y.getLsbD 0)) false t
          = sb (0#w).getLsbD (pp 0 x.getLsbD (y.getLsbD 0)) false t :=
        sb_congr _ _ _ _ _ t (fun u _ => ⟨by simp, rfl⟩)
      rw [h0, ← stage_bit (0#w) x (y.getLsbD 0) 0 t ht]
      cases y.getLsbD 0 <;> simp
    | succ i ih =>
      intro t ht
      show comp (L (i + 1) (accs L (i + 1))) t = _
      rw [etapa, BitVec.mulRec_succ_eq]
      have h1 : sb (accs L (i + 1)) (pp (i + 1) x.getLsbD (y.getLsbD (i + 1))) false t
          = sb (BitVec.mulRec x y i).getLsbD (pp (i + 1) x.getLsbD (y.getLsbD (i + 1))) false t :=
        sb_congr _ _ _ _ _ t (fun u hu => ⟨ih u (by omega), rfl⟩)
      rw [h1, ← stage_bit _ x (y.getLsbD (i + 1)) (i + 1) t ht]
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  rw [passo k t ht, BitVec.getLsbD_mul, BitVec.mulRec_succ_eq]
  have hy : y.getLsbD (k + 1) = false := BitVec.getLsbD_of_ge y (k + 1) (Nat.le_refl _)
  simp [hy]



def soma_0 (x y s : Nat → Bool) (o : Nat) : Bool := (x (0 + o)) ^^ (y (0 + o))
def soma_1 (x y s : Nat → Bool) (o : Nat) : Bool := (x (0 + o) && y (0 + o)) ^^ (y (1 + o)) ^^ (x (1 + o))
def soma_2 (x y s : Nat → Bool) (o : Nat) : Bool := (x (1 + o)) ^^ (s (1 + o) && x (1 + o)) ^^ (x (2 + o)) ^^ (y (2 + o)) ^^ (x (0 + o) && y (0 + o)) ^^ (x (0 + o) && x (1 + o) && y (0 + o)) ^^ (s (1 + o) && x (0 + o) && y (0 + o))
def soma_3 (x y s : Nat → Bool) (o : Nat) : Bool := (x (2 + o)) ^^ (s (2 + o) && x (2 + o)) ^^ (y (2 + o)) ^^ (x (2 + o) && y (2 + o)) ^^ (s (2 + o) && y (2 + o)) ^^ (y (3 + o)) ^^ (x (3 + o))
def soma_4 (x y s : Nat → Bool) (o : Nat) : Bool := (x (3 + o)) ^^ (s (3 + o) && x (3 + o)) ^^ (y (4 + o)) ^^ (y (3 + o)) ^^ (s (3 + o) && y (3 + o)) ^^ (x (3 + o) && y (3 + o)) ^^ (x (4 + o))
def soma_5 (x y s : Nat → Bool) (o : Nat) : Bool := (y (4 + o)) ^^ (s (4 + o) && y (4 + o)) ^^ (y (5 + o)) ^^ (x (5 + o)) ^^ (x (4 + o)) ^^ (s (4 + o) && x (4 + o)) ^^ (x (4 + o) && y (4 + o))
def soma_6 (x y s : Nat → Bool) (o : Nat) : Bool := (x (5 + o)) ^^ (s (5 + o) && x (5 + o)) ^^ (y (6 + o)) ^^ (y (5 + o)) ^^ (s (5 + o) && y (5 + o)) ^^ (x (5 + o) && y (5 + o)) ^^ (x (6 + o))
def soma_7 (x y s : Nat → Bool) (o : Nat) : Bool := (y (6 + o)) ^^ (x (6 + o)) ^^ (x (6 + o) && y (6 + o)) ^^ (s (6 + o) && y (6 + o)) ^^ (s (6 + o) && x (6 + o)) ^^ (y (7 + o)) ^^ (x (7 + o))
def soma_8 (x y s : Nat → Bool) (o : Nat) : Bool := (y (7 + o)) ^^ (s (7 + o) && y (7 + o)) ^^ (y (8 + o)) ^^ (x (8 + o)) ^^ (x (7 + o)) ^^ (s (7 + o) && x (7 + o)) ^^ (x (7 + o) && y (7 + o))
def soma_9 (x y s : Nat → Bool) (o : Nat) : Bool := (y (8 + o)) ^^ (s (8 + o) && y (8 + o)) ^^ (y (9 + o)) ^^ (x (9 + o)) ^^ (x (8 + o)) ^^ (x (8 + o) && y (8 + o)) ^^ (s (8 + o) && x (8 + o))
def soma_10 (x y s : Nat → Bool) (o : Nat) : Bool := (y (9 + o)) ^^ (s (9 + o) && y (9 + o)) ^^ (y (10 + o)) ^^ (x (10 + o)) ^^ (x (9 + o)) ^^ (x (9 + o) && y (9 + o)) ^^ (s (9 + o) && x (9 + o))
def soma_11 (x y s : Nat → Bool) (o : Nat) : Bool := (y (10 + o)) ^^ (s (10 + o) && y (10 + o)) ^^ (y (11 + o)) ^^ (x (11 + o)) ^^ (x (10 + o)) ^^ (s (10 + o) && x (10 + o)) ^^ (x (10 + o) && y (10 + o))
def soma_12 (x y s : Nat → Bool) (o : Nat) : Bool := (y (11 + o)) ^^ (s (11 + o) && y (11 + o)) ^^ (y (12 + o)) ^^ (x (12 + o)) ^^ (x (11 + o)) ^^ (s (11 + o) && x (11 + o)) ^^ (x (11 + o) && y (11 + o))
def soma_13 (x y s : Nat → Bool) (o : Nat) : Bool := (y (12 + o)) ^^ (s (12 + o) && y (12 + o)) ^^ (x (12 + o)) ^^ (x (12 + o) && y (12 + o)) ^^ (s (12 + o) && x (12 + o)) ^^ (x (13 + o)) ^^ (y (13 + o))
def soma_14 (x y s : Nat → Bool) (o : Nat) : Bool := (y (13 + o)) ^^ (s (13 + o) && y (13 + o)) ^^ (y (14 + o)) ^^ (x (14 + o)) ^^ (x (13 + o)) ^^ (x (13 + o) && y (13 + o)) ^^ (s (13 + o) && x (13 + o))
def soma_15 (x y s : Nat → Bool) (o : Nat) : Bool := (x (14 + o)) ^^ (y (14 + o)) ^^ (x (14 + o) && y (14 + o)) ^^ (s (14 + o) && x (14 + o)) ^^ (s (14 + o) && y (14 + o)) ^^ (y (15 + o)) ^^ (x (15 + o))
def soma_16 (x y s : Nat → Bool) (o : Nat) : Bool := (y (15 + o)) ^^ (x (15 + o)) ^^ (x (15 + o) && y (15 + o)) ^^ (s (15 + o) && y (15 + o)) ^^ (s (15 + o) && x (15 + o)) ^^ (y (16 + o)) ^^ (x (16 + o))
def soma_17 (x y s : Nat → Bool) (o : Nat) : Bool := (x (16 + o)) ^^ (s (16 + o) && x (16 + o)) ^^ (y (16 + o)) ^^ (s (16 + o) && y (16 + o)) ^^ (x (16 + o) && y (16 + o)) ^^ (y (17 + o)) ^^ (x (17 + o))
def soma_18 (x y s : Nat → Bool) (o : Nat) : Bool := (y (17 + o)) ^^ (s (17 + o) && y (17 + o)) ^^ (x (17 + o)) ^^ (x (17 + o) && y (17 + o)) ^^ (s (17 + o) && x (17 + o)) ^^ (x (18 + o)) ^^ (y (18 + o))
def soma_19 (x y s : Nat → Bool) (o : Nat) : Bool := (y (18 + o)) ^^ (s (18 + o) && y (18 + o)) ^^ (y (19 + o)) ^^ (x (19 + o)) ^^ (x (18 + o)) ^^ (x (18 + o) && y (18 + o)) ^^ (s (18 + o) && x (18 + o))
def soma_20 (x y s : Nat → Bool) (o : Nat) : Bool := (x (19 + o)) ^^ (s (19 + o) && x (19 + o)) ^^ (y (20 + o)) ^^ (y (19 + o)) ^^ (s (19 + o) && y (19 + o)) ^^ (x (19 + o) && y (19 + o)) ^^ (x (20 + o))
def soma_21 (x y s : Nat → Bool) (o : Nat) : Bool := (y (20 + o)) ^^ (x (20 + o)) ^^ (x (20 + o) && y (20 + o)) ^^ (s (20 + o) && y (20 + o)) ^^ (s (20 + o) && x (20 + o)) ^^ (y (21 + o)) ^^ (x (21 + o))
def soma_22 (x y s : Nat → Bool) (o : Nat) : Bool := (y (21 + o)) ^^ (s (21 + o) && y (21 + o)) ^^ (y (22 + o)) ^^ (x (22 + o)) ^^ (x (21 + o)) ^^ (s (21 + o) && x (21 + o)) ^^ (x (21 + o) && y (21 + o))
def soma_23 (x y s : Nat → Bool) (o : Nat) : Bool := (x (22 + o)) ^^ (y (22 + o)) ^^ (x (22 + o) && y (22 + o)) ^^ (s (22 + o) && x (22 + o)) ^^ (s (22 + o) && y (22 + o)) ^^ (y (23 + o)) ^^ (x (23 + o))
def soma_24 (x y s : Nat → Bool) (o : Nat) : Bool := (y (23 + o)) ^^ (s (23 + o) && y (23 + o)) ^^ (y (24 + o)) ^^ (x (24 + o)) ^^ (x (23 + o)) ^^ (s (23 + o) && x (23 + o)) ^^ (x (23 + o) && y (23 + o))
def soma_25 (x y s : Nat → Bool) (o : Nat) : Bool := (y (24 + o)) ^^ (s (24 + o) && y (24 + o)) ^^ (x (24 + o)) ^^ (x (24 + o) && y (24 + o)) ^^ (s (24 + o) && x (24 + o)) ^^ (y (25 + o)) ^^ (x (25 + o))
def soma_26 (x y s : Nat → Bool) (o : Nat) : Bool := (x (25 + o)) ^^ (y (25 + o)) ^^ (x (25 + o) && y (25 + o)) ^^ (x (26 + o)) ^^ (s (25 + o) && x (25 + o)) ^^ (s (25 + o) && y (25 + o)) ^^ (y (26 + o))
def soma_27 (x y s : Nat → Bool) (o : Nat) : Bool := (x (26 + o)) ^^ (s (26 + o) && x (26 + o)) ^^ (y (27 + o)) ^^ (y (26 + o)) ^^ (s (26 + o) && y (26 + o)) ^^ (x (26 + o) && y (26 + o)) ^^ (x (27 + o))
def soma_28 (x y s : Nat → Bool) (o : Nat) : Bool := (y (27 + o)) ^^ (x (27 + o)) ^^ (x (27 + o) && y (27 + o)) ^^ (s (27 + o) && y (27 + o)) ^^ (s (27 + o) && x (27 + o)) ^^ (y (28 + o)) ^^ (x (28 + o))
def soma_29 (x y s : Nat → Bool) (o : Nat) : Bool := (x (28 + o)) ^^ (y (28 + o)) ^^ (x (28 + o) && y (28 + o)) ^^ (s (28 + o) && x (28 + o)) ^^ (s (28 + o) && y (28 + o)) ^^ (y (29 + o)) ^^ (x (29 + o))
def soma_30 (x y s : Nat → Bool) (o : Nat) : Bool := (y (29 + o)) ^^ (x (29 + o)) ^^ (x (29 + o) && y (29 + o)) ^^ (s (29 + o) && y (29 + o)) ^^ (s (29 + o) && x (29 + o)) ^^ (y (30 + o)) ^^ (x (30 + o))
def soma_31 (x y s : Nat → Bool) (o : Nat) : Bool := (s (30 + o)) ^^ (s (30 + o) && x (30 + o)) ^^ (y (31 + o)) ^^ (y (30 + o)) ^^ (x (30 + o) && y (30 + o)) ^^ (s (30 + o) && y (30 + o)) ^^ (x (31 + o))

theorem cel_soma_0 (x y : Nat → Bool) : soma_0 x y (sb x y false) 0 = sb x y false 0 := by
  simp only [soma_0, sb, Nat.add_zero]
  try rw [rc_zero]
  try simp only []
  generalize x 0 = g0
  generalize y 0 = g1
  revert g0 g1
  decide

theorem loc_soma_0 (x y s s' : Nat → Bool) (h : ∀ t, t < 0 → s t = s' t) : soma_0 x y s 0 = soma_0 x y s' 0 := by
  simp only [soma_0, Nat.add_zero]

theorem cel_soma_1 (x y : Nat → Bool) : soma_1 x y (sb x y false) 0 = sb x y false 1 := by
  simp only [soma_1, sb, Nat.add_zero]
  have e1 : rc x y false 1 = Bool.atLeastTwo (x 0) (y 0) (rc x y false 0) := rfl
  rw [e1]
  try rw [rc_zero]
  try simp only []
  generalize x 0 = g0
  generalize x 1 = g1
  generalize y 0 = g2
  generalize y 1 = g3
  revert g0 g1 g2 g3
  decide

theorem loc_soma_1 (x y s s' : Nat → Bool) (h : ∀ t, t < 1 → s t = s' t) : soma_1 x y s 0 = soma_1 x y s' 0 := by
  simp only [soma_1, Nat.add_zero]

theorem cel_soma_2 (x y : Nat → Bool) : soma_2 x y (sb x y false) 0 = sb x y false 2 := by
  simp only [soma_2, sb, Nat.add_zero]
  have e2 : rc x y false 2 = Bool.atLeastTwo (x 1) (y 1) (rc x y false 1) := rfl
  rw [e2]
  have e1 : rc x y false 1 = Bool.atLeastTwo (x 0) (y 0) (rc x y false 0) := rfl
  rw [e1]
  try rw [rc_zero]
  try simp only []
  generalize x 0 = g0
  generalize x 1 = g1
  generalize x 2 = g2
  generalize y 0 = g3
  generalize y 1 = g4
  generalize y 2 = g5
  revert g0 g1 g2 g3 g4 g5
  decide

theorem loc_soma_2 (x y s s' : Nat → Bool) (h : ∀ t, t < 2 → s t = s' t) : soma_2 x y s 0 = soma_2 x y s' 0 := by
  simp only [soma_2, Nat.add_zero, h 1 (by decide)]

theorem cel_soma_3 (x y : Nat → Bool) : soma_3 x y (sb x y false) 0 = sb x y false 3 := by
  simp only [soma_3, sb, Nat.add_zero]
  have e3 : rc x y false 3 = Bool.atLeastTwo (x 2) (y 2) (rc x y false 2) := rfl
  rw [e3]
  try simp only []
  generalize x 2 = g0
  generalize x 3 = g1
  generalize y 2 = g2
  generalize y 3 = g3
  generalize rc x y false 2 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_3 (x y s s' : Nat → Bool) (h : ∀ t, t < 3 → s t = s' t) : soma_3 x y s 0 = soma_3 x y s' 0 := by
  simp only [soma_3, Nat.add_zero, h 2 (by decide)]

theorem cel_soma_4 (x y : Nat → Bool) : soma_4 x y (sb x y false) 0 = sb x y false 4 := by
  simp only [soma_4, sb, Nat.add_zero]
  have e4 : rc x y false 4 = Bool.atLeastTwo (x 3) (y 3) (rc x y false 3) := rfl
  rw [e4]
  try simp only []
  generalize x 3 = g0
  generalize x 4 = g1
  generalize y 3 = g2
  generalize y 4 = g3
  generalize rc x y false 3 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_4 (x y s s' : Nat → Bool) (h : ∀ t, t < 4 → s t = s' t) : soma_4 x y s 0 = soma_4 x y s' 0 := by
  simp only [soma_4, Nat.add_zero, h 3 (by decide)]

theorem cel_soma_5 (x y : Nat → Bool) : soma_5 x y (sb x y false) 0 = sb x y false 5 := by
  simp only [soma_5, sb, Nat.add_zero]
  have e5 : rc x y false 5 = Bool.atLeastTwo (x 4) (y 4) (rc x y false 4) := rfl
  rw [e5]
  try simp only []
  generalize x 4 = g0
  generalize x 5 = g1
  generalize y 4 = g2
  generalize y 5 = g3
  generalize rc x y false 4 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_5 (x y s s' : Nat → Bool) (h : ∀ t, t < 5 → s t = s' t) : soma_5 x y s 0 = soma_5 x y s' 0 := by
  simp only [soma_5, Nat.add_zero, h 4 (by decide)]

theorem cel_soma_6 (x y : Nat → Bool) : soma_6 x y (sb x y false) 0 = sb x y false 6 := by
  simp only [soma_6, sb, Nat.add_zero]
  have e6 : rc x y false 6 = Bool.atLeastTwo (x 5) (y 5) (rc x y false 5) := rfl
  rw [e6]
  try simp only []
  generalize x 5 = g0
  generalize x 6 = g1
  generalize y 5 = g2
  generalize y 6 = g3
  generalize rc x y false 5 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_6 (x y s s' : Nat → Bool) (h : ∀ t, t < 6 → s t = s' t) : soma_6 x y s 0 = soma_6 x y s' 0 := by
  simp only [soma_6, Nat.add_zero, h 5 (by decide)]

theorem cel_soma_7 (x y : Nat → Bool) : soma_7 x y (sb x y false) 0 = sb x y false 7 := by
  simp only [soma_7, sb, Nat.add_zero]
  have e7 : rc x y false 7 = Bool.atLeastTwo (x 6) (y 6) (rc x y false 6) := rfl
  rw [e7]
  try simp only []
  generalize x 6 = g0
  generalize x 7 = g1
  generalize y 6 = g2
  generalize y 7 = g3
  generalize rc x y false 6 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_7 (x y s s' : Nat → Bool) (h : ∀ t, t < 7 → s t = s' t) : soma_7 x y s 0 = soma_7 x y s' 0 := by
  simp only [soma_7, Nat.add_zero, h 6 (by decide)]

theorem cel_soma_8 (x y : Nat → Bool) : soma_8 x y (sb x y false) 0 = sb x y false 8 := by
  simp only [soma_8, sb, Nat.add_zero]
  have e8 : rc x y false 8 = Bool.atLeastTwo (x 7) (y 7) (rc x y false 7) := rfl
  rw [e8]
  try simp only []
  generalize x 7 = g0
  generalize x 8 = g1
  generalize y 7 = g2
  generalize y 8 = g3
  generalize rc x y false 7 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_8 (x y s s' : Nat → Bool) (h : ∀ t, t < 8 → s t = s' t) : soma_8 x y s 0 = soma_8 x y s' 0 := by
  simp only [soma_8, Nat.add_zero, h 7 (by decide)]

theorem cel_soma_9 (x y : Nat → Bool) : soma_9 x y (sb x y false) 0 = sb x y false 9 := by
  simp only [soma_9, sb, Nat.add_zero]
  have e9 : rc x y false 9 = Bool.atLeastTwo (x 8) (y 8) (rc x y false 8) := rfl
  rw [e9]
  try simp only []
  generalize x 8 = g0
  generalize x 9 = g1
  generalize y 8 = g2
  generalize y 9 = g3
  generalize rc x y false 8 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_9 (x y s s' : Nat → Bool) (h : ∀ t, t < 9 → s t = s' t) : soma_9 x y s 0 = soma_9 x y s' 0 := by
  simp only [soma_9, Nat.add_zero, h 8 (by decide)]

theorem cel_soma_10 (x y : Nat → Bool) : soma_10 x y (sb x y false) 0 = sb x y false 10 := by
  simp only [soma_10, sb, Nat.add_zero]
  have e10 : rc x y false 10 = Bool.atLeastTwo (x 9) (y 9) (rc x y false 9) := rfl
  rw [e10]
  try simp only []
  generalize x 9 = g0
  generalize x 10 = g1
  generalize y 9 = g2
  generalize y 10 = g3
  generalize rc x y false 9 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_10 (x y s s' : Nat → Bool) (h : ∀ t, t < 10 → s t = s' t) : soma_10 x y s 0 = soma_10 x y s' 0 := by
  simp only [soma_10, Nat.add_zero, h 9 (by decide)]

theorem cel_soma_11 (x y : Nat → Bool) : soma_11 x y (sb x y false) 0 = sb x y false 11 := by
  simp only [soma_11, sb, Nat.add_zero]
  have e11 : rc x y false 11 = Bool.atLeastTwo (x 10) (y 10) (rc x y false 10) := rfl
  rw [e11]
  try simp only []
  generalize x 10 = g0
  generalize x 11 = g1
  generalize y 10 = g2
  generalize y 11 = g3
  generalize rc x y false 10 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_11 (x y s s' : Nat → Bool) (h : ∀ t, t < 11 → s t = s' t) : soma_11 x y s 0 = soma_11 x y s' 0 := by
  simp only [soma_11, Nat.add_zero, h 10 (by decide)]

theorem cel_soma_12 (x y : Nat → Bool) : soma_12 x y (sb x y false) 0 = sb x y false 12 := by
  simp only [soma_12, sb, Nat.add_zero]
  have e12 : rc x y false 12 = Bool.atLeastTwo (x 11) (y 11) (rc x y false 11) := rfl
  rw [e12]
  try simp only []
  generalize x 11 = g0
  generalize x 12 = g1
  generalize y 11 = g2
  generalize y 12 = g3
  generalize rc x y false 11 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_12 (x y s s' : Nat → Bool) (h : ∀ t, t < 12 → s t = s' t) : soma_12 x y s 0 = soma_12 x y s' 0 := by
  simp only [soma_12, Nat.add_zero, h 11 (by decide)]

theorem cel_soma_13 (x y : Nat → Bool) : soma_13 x y (sb x y false) 0 = sb x y false 13 := by
  simp only [soma_13, sb, Nat.add_zero]
  have e13 : rc x y false 13 = Bool.atLeastTwo (x 12) (y 12) (rc x y false 12) := rfl
  rw [e13]
  try simp only []
  generalize x 12 = g0
  generalize x 13 = g1
  generalize y 12 = g2
  generalize y 13 = g3
  generalize rc x y false 12 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_13 (x y s s' : Nat → Bool) (h : ∀ t, t < 13 → s t = s' t) : soma_13 x y s 0 = soma_13 x y s' 0 := by
  simp only [soma_13, Nat.add_zero, h 12 (by decide)]

theorem cel_soma_14 (x y : Nat → Bool) : soma_14 x y (sb x y false) 0 = sb x y false 14 := by
  simp only [soma_14, sb, Nat.add_zero]
  have e14 : rc x y false 14 = Bool.atLeastTwo (x 13) (y 13) (rc x y false 13) := rfl
  rw [e14]
  try simp only []
  generalize x 13 = g0
  generalize x 14 = g1
  generalize y 13 = g2
  generalize y 14 = g3
  generalize rc x y false 13 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_14 (x y s s' : Nat → Bool) (h : ∀ t, t < 14 → s t = s' t) : soma_14 x y s 0 = soma_14 x y s' 0 := by
  simp only [soma_14, Nat.add_zero, h 13 (by decide)]

theorem cel_soma_15 (x y : Nat → Bool) : soma_15 x y (sb x y false) 0 = sb x y false 15 := by
  simp only [soma_15, sb, Nat.add_zero]
  have e15 : rc x y false 15 = Bool.atLeastTwo (x 14) (y 14) (rc x y false 14) := rfl
  rw [e15]
  try simp only []
  generalize x 14 = g0
  generalize x 15 = g1
  generalize y 14 = g2
  generalize y 15 = g3
  generalize rc x y false 14 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_15 (x y s s' : Nat → Bool) (h : ∀ t, t < 15 → s t = s' t) : soma_15 x y s 0 = soma_15 x y s' 0 := by
  simp only [soma_15, Nat.add_zero, h 14 (by decide)]

theorem cel_soma_16 (x y : Nat → Bool) : soma_16 x y (sb x y false) 0 = sb x y false 16 := by
  simp only [soma_16, sb, Nat.add_zero]
  have e16 : rc x y false 16 = Bool.atLeastTwo (x 15) (y 15) (rc x y false 15) := rfl
  rw [e16]
  try simp only []
  generalize x 15 = g0
  generalize x 16 = g1
  generalize y 15 = g2
  generalize y 16 = g3
  generalize rc x y false 15 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_16 (x y s s' : Nat → Bool) (h : ∀ t, t < 16 → s t = s' t) : soma_16 x y s 0 = soma_16 x y s' 0 := by
  simp only [soma_16, Nat.add_zero, h 15 (by decide)]

theorem cel_soma_17 (x y : Nat → Bool) : soma_17 x y (sb x y false) 0 = sb x y false 17 := by
  simp only [soma_17, sb, Nat.add_zero]
  have e17 : rc x y false 17 = Bool.atLeastTwo (x 16) (y 16) (rc x y false 16) := rfl
  rw [e17]
  try simp only []
  generalize x 16 = g0
  generalize x 17 = g1
  generalize y 16 = g2
  generalize y 17 = g3
  generalize rc x y false 16 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_17 (x y s s' : Nat → Bool) (h : ∀ t, t < 17 → s t = s' t) : soma_17 x y s 0 = soma_17 x y s' 0 := by
  simp only [soma_17, Nat.add_zero, h 16 (by decide)]

theorem cel_soma_18 (x y : Nat → Bool) : soma_18 x y (sb x y false) 0 = sb x y false 18 := by
  simp only [soma_18, sb, Nat.add_zero]
  have e18 : rc x y false 18 = Bool.atLeastTwo (x 17) (y 17) (rc x y false 17) := rfl
  rw [e18]
  try simp only []
  generalize x 17 = g0
  generalize x 18 = g1
  generalize y 17 = g2
  generalize y 18 = g3
  generalize rc x y false 17 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_18 (x y s s' : Nat → Bool) (h : ∀ t, t < 18 → s t = s' t) : soma_18 x y s 0 = soma_18 x y s' 0 := by
  simp only [soma_18, Nat.add_zero, h 17 (by decide)]

theorem cel_soma_19 (x y : Nat → Bool) : soma_19 x y (sb x y false) 0 = sb x y false 19 := by
  simp only [soma_19, sb, Nat.add_zero]
  have e19 : rc x y false 19 = Bool.atLeastTwo (x 18) (y 18) (rc x y false 18) := rfl
  rw [e19]
  try simp only []
  generalize x 18 = g0
  generalize x 19 = g1
  generalize y 18 = g2
  generalize y 19 = g3
  generalize rc x y false 18 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_19 (x y s s' : Nat → Bool) (h : ∀ t, t < 19 → s t = s' t) : soma_19 x y s 0 = soma_19 x y s' 0 := by
  simp only [soma_19, Nat.add_zero, h 18 (by decide)]

theorem cel_soma_20 (x y : Nat → Bool) : soma_20 x y (sb x y false) 0 = sb x y false 20 := by
  simp only [soma_20, sb, Nat.add_zero]
  have e20 : rc x y false 20 = Bool.atLeastTwo (x 19) (y 19) (rc x y false 19) := rfl
  rw [e20]
  try simp only []
  generalize x 19 = g0
  generalize x 20 = g1
  generalize y 19 = g2
  generalize y 20 = g3
  generalize rc x y false 19 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_20 (x y s s' : Nat → Bool) (h : ∀ t, t < 20 → s t = s' t) : soma_20 x y s 0 = soma_20 x y s' 0 := by
  simp only [soma_20, Nat.add_zero, h 19 (by decide)]

theorem cel_soma_21 (x y : Nat → Bool) : soma_21 x y (sb x y false) 0 = sb x y false 21 := by
  simp only [soma_21, sb, Nat.add_zero]
  have e21 : rc x y false 21 = Bool.atLeastTwo (x 20) (y 20) (rc x y false 20) := rfl
  rw [e21]
  try simp only []
  generalize x 20 = g0
  generalize x 21 = g1
  generalize y 20 = g2
  generalize y 21 = g3
  generalize rc x y false 20 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_21 (x y s s' : Nat → Bool) (h : ∀ t, t < 21 → s t = s' t) : soma_21 x y s 0 = soma_21 x y s' 0 := by
  simp only [soma_21, Nat.add_zero, h 20 (by decide)]

theorem cel_soma_22 (x y : Nat → Bool) : soma_22 x y (sb x y false) 0 = sb x y false 22 := by
  simp only [soma_22, sb, Nat.add_zero]
  have e22 : rc x y false 22 = Bool.atLeastTwo (x 21) (y 21) (rc x y false 21) := rfl
  rw [e22]
  try simp only []
  generalize x 21 = g0
  generalize x 22 = g1
  generalize y 21 = g2
  generalize y 22 = g3
  generalize rc x y false 21 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_22 (x y s s' : Nat → Bool) (h : ∀ t, t < 22 → s t = s' t) : soma_22 x y s 0 = soma_22 x y s' 0 := by
  simp only [soma_22, Nat.add_zero, h 21 (by decide)]

theorem cel_soma_23 (x y : Nat → Bool) : soma_23 x y (sb x y false) 0 = sb x y false 23 := by
  simp only [soma_23, sb, Nat.add_zero]
  have e23 : rc x y false 23 = Bool.atLeastTwo (x 22) (y 22) (rc x y false 22) := rfl
  rw [e23]
  try simp only []
  generalize x 22 = g0
  generalize x 23 = g1
  generalize y 22 = g2
  generalize y 23 = g3
  generalize rc x y false 22 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_23 (x y s s' : Nat → Bool) (h : ∀ t, t < 23 → s t = s' t) : soma_23 x y s 0 = soma_23 x y s' 0 := by
  simp only [soma_23, Nat.add_zero, h 22 (by decide)]

theorem cel_soma_24 (x y : Nat → Bool) : soma_24 x y (sb x y false) 0 = sb x y false 24 := by
  simp only [soma_24, sb, Nat.add_zero]
  have e24 : rc x y false 24 = Bool.atLeastTwo (x 23) (y 23) (rc x y false 23) := rfl
  rw [e24]
  try simp only []
  generalize x 23 = g0
  generalize x 24 = g1
  generalize y 23 = g2
  generalize y 24 = g3
  generalize rc x y false 23 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_24 (x y s s' : Nat → Bool) (h : ∀ t, t < 24 → s t = s' t) : soma_24 x y s 0 = soma_24 x y s' 0 := by
  simp only [soma_24, Nat.add_zero, h 23 (by decide)]

theorem cel_soma_25 (x y : Nat → Bool) : soma_25 x y (sb x y false) 0 = sb x y false 25 := by
  simp only [soma_25, sb, Nat.add_zero]
  have e25 : rc x y false 25 = Bool.atLeastTwo (x 24) (y 24) (rc x y false 24) := rfl
  rw [e25]
  try simp only []
  generalize x 24 = g0
  generalize x 25 = g1
  generalize y 24 = g2
  generalize y 25 = g3
  generalize rc x y false 24 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_25 (x y s s' : Nat → Bool) (h : ∀ t, t < 25 → s t = s' t) : soma_25 x y s 0 = soma_25 x y s' 0 := by
  simp only [soma_25, Nat.add_zero, h 24 (by decide)]

theorem cel_soma_26 (x y : Nat → Bool) : soma_26 x y (sb x y false) 0 = sb x y false 26 := by
  simp only [soma_26, sb, Nat.add_zero]
  have e26 : rc x y false 26 = Bool.atLeastTwo (x 25) (y 25) (rc x y false 25) := rfl
  rw [e26]
  try simp only []
  generalize x 25 = g0
  generalize x 26 = g1
  generalize y 25 = g2
  generalize y 26 = g3
  generalize rc x y false 25 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_26 (x y s s' : Nat → Bool) (h : ∀ t, t < 26 → s t = s' t) : soma_26 x y s 0 = soma_26 x y s' 0 := by
  simp only [soma_26, Nat.add_zero, h 25 (by decide)]

theorem cel_soma_27 (x y : Nat → Bool) : soma_27 x y (sb x y false) 0 = sb x y false 27 := by
  simp only [soma_27, sb, Nat.add_zero]
  have e27 : rc x y false 27 = Bool.atLeastTwo (x 26) (y 26) (rc x y false 26) := rfl
  rw [e27]
  try simp only []
  generalize x 26 = g0
  generalize x 27 = g1
  generalize y 26 = g2
  generalize y 27 = g3
  generalize rc x y false 26 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_27 (x y s s' : Nat → Bool) (h : ∀ t, t < 27 → s t = s' t) : soma_27 x y s 0 = soma_27 x y s' 0 := by
  simp only [soma_27, Nat.add_zero, h 26 (by decide)]

theorem cel_soma_28 (x y : Nat → Bool) : soma_28 x y (sb x y false) 0 = sb x y false 28 := by
  simp only [soma_28, sb, Nat.add_zero]
  have e28 : rc x y false 28 = Bool.atLeastTwo (x 27) (y 27) (rc x y false 27) := rfl
  rw [e28]
  try simp only []
  generalize x 27 = g0
  generalize x 28 = g1
  generalize y 27 = g2
  generalize y 28 = g3
  generalize rc x y false 27 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_28 (x y s s' : Nat → Bool) (h : ∀ t, t < 28 → s t = s' t) : soma_28 x y s 0 = soma_28 x y s' 0 := by
  simp only [soma_28, Nat.add_zero, h 27 (by decide)]

theorem cel_soma_29 (x y : Nat → Bool) : soma_29 x y (sb x y false) 0 = sb x y false 29 := by
  simp only [soma_29, sb, Nat.add_zero]
  have e29 : rc x y false 29 = Bool.atLeastTwo (x 28) (y 28) (rc x y false 28) := rfl
  rw [e29]
  try simp only []
  generalize x 28 = g0
  generalize x 29 = g1
  generalize y 28 = g2
  generalize y 29 = g3
  generalize rc x y false 28 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_29 (x y s s' : Nat → Bool) (h : ∀ t, t < 29 → s t = s' t) : soma_29 x y s 0 = soma_29 x y s' 0 := by
  simp only [soma_29, Nat.add_zero, h 28 (by decide)]

theorem cel_soma_30 (x y : Nat → Bool) : soma_30 x y (sb x y false) 0 = sb x y false 30 := by
  simp only [soma_30, sb, Nat.add_zero]
  have e30 : rc x y false 30 = Bool.atLeastTwo (x 29) (y 29) (rc x y false 29) := rfl
  rw [e30]
  try simp only []
  generalize x 29 = g0
  generalize x 30 = g1
  generalize y 29 = g2
  generalize y 30 = g3
  generalize rc x y false 29 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_30 (x y s s' : Nat → Bool) (h : ∀ t, t < 30 → s t = s' t) : soma_30 x y s 0 = soma_30 x y s' 0 := by
  simp only [soma_30, Nat.add_zero, h 29 (by decide)]

theorem cel_soma_31 (x y : Nat → Bool) : soma_31 x y (sb x y false) 0 = sb x y false 31 := by
  simp only [soma_31, sb, Nat.add_zero]
  have e31 : rc x y false 31 = Bool.atLeastTwo (x 30) (y 30) (rc x y false 30) := rfl
  rw [e31]
  try simp only []
  generalize x 30 = g0
  generalize x 31 = g1
  generalize y 30 = g2
  generalize y 31 = g3
  generalize rc x y false 30 = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_31 (x y s s' : Nat → Bool) (h : ∀ t, t < 31 → s t = s' t) : soma_31 x y s 0 = soma_31 x y s' 0 := by
  simp only [soma_31, Nat.add_zero, h 30 (by decide)]

theorem cel_soma_31_d (x y : Nat → Bool) (o : Nat) : soma_31 x y (sb x y false) o = sb x y false (31 + o) := by
  simp only [soma_31, sb]
  have e31 : rc x y false (31 + o) = Bool.atLeastTwo (x (30 + o)) (y (30 + o)) (rc x y false (30 + o)) := by rw [show (31 : Nat) + o = (30 + o) + 1 by omega]; rfl
  rw [e31]
  try simp only []
  generalize x (30 + o) = g0
  generalize x (31 + o) = g1
  generalize y (30 + o) = g2
  generalize y (31 + o) = g3
  generalize rc x y false (30 + o) = g4
  revert g0 g1 g2 g3 g4
  decide

theorem loc_soma_31_d (x y s s' : Nat → Bool) (o : Nat) (h : ∀ t, t < 31 + o → s t = s' t) : soma_31 x y s o = soma_31 x y s' o := by
  simp only [soma_31, h (30 + o) (by omega)]

def L_soma (x y : Nat → Bool) (j : Nat) (s : Nat → Bool) : Bool :=
  match j with
  | 0 => soma_0 x y s 0
  | 1 => soma_1 x y s 0
  | 2 => soma_2 x y s 0
  | 3 => soma_3 x y s 0
  | 4 => soma_4 x y s 0
  | 5 => soma_5 x y s 0
  | 6 => soma_6 x y s 0
  | 7 => soma_7 x y s 0
  | 8 => soma_8 x y s 0
  | 9 => soma_9 x y s 0
  | 10 => soma_10 x y s 0
  | 11 => soma_11 x y s 0
  | 12 => soma_12 x y s 0
  | 13 => soma_13 x y s 0
  | 14 => soma_14 x y s 0
  | 15 => soma_15 x y s 0
  | 16 => soma_16 x y s 0
  | 17 => soma_17 x y s 0
  | 18 => soma_18 x y s 0
  | 19 => soma_19 x y s 0
  | 20 => soma_20 x y s 0
  | 21 => soma_21 x y s 0
  | 22 => soma_22 x y s 0
  | 23 => soma_23 x y s 0
  | 24 => soma_24 x y s 0
  | 25 => soma_25 x y s 0
  | 26 => soma_26 x y s 0
  | 27 => soma_27 x y s 0
  | 28 => soma_28 x y s 0
  | 29 => soma_29 x y s 0
  | 30 => soma_30 x y s 0
  | 31 => soma_31 x y s 0
  | n + 32 => soma_31 x y s (n + 1)

theorem L_soma_loc (x y : Nat → Bool) : ∀ j s s', (∀ t, t < j → s t = s' t) → L_soma x y j s = L_soma x y j s' := by
  intro j s s' h
  match j with
  | 0 => exact loc_soma_0 x y s s' h
  | 1 => exact loc_soma_1 x y s s' h
  | 2 => exact loc_soma_2 x y s s' h
  | 3 => exact loc_soma_3 x y s s' h
  | 4 => exact loc_soma_4 x y s s' h
  | 5 => exact loc_soma_5 x y s s' h
  | 6 => exact loc_soma_6 x y s s' h
  | 7 => exact loc_soma_7 x y s s' h
  | 8 => exact loc_soma_8 x y s s' h
  | 9 => exact loc_soma_9 x y s s' h
  | 10 => exact loc_soma_10 x y s s' h
  | 11 => exact loc_soma_11 x y s s' h
  | 12 => exact loc_soma_12 x y s s' h
  | 13 => exact loc_soma_13 x y s s' h
  | 14 => exact loc_soma_14 x y s s' h
  | 15 => exact loc_soma_15 x y s s' h
  | 16 => exact loc_soma_16 x y s s' h
  | 17 => exact loc_soma_17 x y s s' h
  | 18 => exact loc_soma_18 x y s s' h
  | 19 => exact loc_soma_19 x y s s' h
  | 20 => exact loc_soma_20 x y s s' h
  | 21 => exact loc_soma_21 x y s s' h
  | 22 => exact loc_soma_22 x y s s' h
  | 23 => exact loc_soma_23 x y s s' h
  | 24 => exact loc_soma_24 x y s s' h
  | 25 => exact loc_soma_25 x y s s' h
  | 26 => exact loc_soma_26 x y s s' h
  | 27 => exact loc_soma_27 x y s s' h
  | 28 => exact loc_soma_28 x y s s' h
  | 29 => exact loc_soma_29 x y s s' h
  | 30 => exact loc_soma_30 x y s s' h
  | 31 => exact loc_soma_31 x y s s' h
  | n + 32 => exact loc_soma_31_d x y s s' (n + 1) (fun t ht => h t (by omega))

theorem L_soma_cel (x y : Nat → Bool) : ∀ j, L_soma x y j (sb x y false) = sb x y false j := by
  intro j
  match j with
  | 0 => exact cel_soma_0 x y
  | 1 => exact cel_soma_1 x y
  | 2 => exact cel_soma_2 x y
  | 3 => exact cel_soma_3 x y
  | 4 => exact cel_soma_4 x y
  | 5 => exact cel_soma_5 x y
  | 6 => exact cel_soma_6 x y
  | 7 => exact cel_soma_7 x y
  | 8 => exact cel_soma_8 x y
  | 9 => exact cel_soma_9 x y
  | 10 => exact cel_soma_10 x y
  | 11 => exact cel_soma_11 x y
  | 12 => exact cel_soma_12 x y
  | 13 => exact cel_soma_13 x y
  | 14 => exact cel_soma_14 x y
  | 15 => exact cel_soma_15 x y
  | 16 => exact cel_soma_16 x y
  | 17 => exact cel_soma_17 x y
  | 18 => exact cel_soma_18 x y
  | 19 => exact cel_soma_19 x y
  | 20 => exact cel_soma_20 x y
  | 21 => exact cel_soma_21 x y
  | 22 => exact cel_soma_22 x y
  | 23 => exact cel_soma_23 x y
  | 24 => exact cel_soma_24 x y
  | 25 => exact cel_soma_25 x y
  | 26 => exact cel_soma_26 x y
  | 27 => exact cel_soma_27 x y
  | 28 => exact cel_soma_28 x y
  | 29 => exact cel_soma_29 x y
  | 30 => exact cel_soma_30 x y
  | 31 => exact cel_soma_31 x y
  | n + 32 => simp only [L_soma]; rw [cel_soma_31_d]; congr 1; omega

theorem B1_soma {w : Nat} (x y : BitVec w) (j : Nat) (hj : j < w) :
    comp (L_soma x.getLsbD y.getLsbD) j = (x + y).getLsbD j := by
  rw [add_bit x y hj]
  exact comp_ok _ _ (L_soma_loc _ _) (L_soma_cel _ _) j

end P196
