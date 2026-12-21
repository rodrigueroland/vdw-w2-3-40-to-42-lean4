/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 43) > 1566` (`w(2; 3, 43) >= 1567`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_43_1566

def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => starts m d j &&& (m >>> ((j + 1) * d))

theorem start_bit {m d a j : Nat} (h : ∀ i ≤ j, m.testBit (a + i * d)) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero =>
    have h0 := h 0 (Nat.le_refl 0)
    simpa [starts] using h0
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨ih (fun i hi => h i (Nat.le_succ_of_le hi)), ?_⟩
    have hs := h (j + 1) (Nat.le_refl (j + 1))
    simpa [Nat.add_comm] using hs

def clear (N k m : Nat) : Bool :=
  (List.range ((N - 1) / (k - 1))).all fun d => starts m (d + 1) (k - 1) == 0

def red : Nat := 0x220000000000404080080000000001008000002180000001002c00000000420000000008000008514000040000000002120000211000000020008000000408000082014100020000020032800040010000408000800204000000000100080000001000000000ca010000004100000020000000001000408004000404000100208000000084000104200000000020400201080a0000005000010000821004000208006000200002000000000104040080800000200010000008000800000000400021

def blue : Nat := (2 ^ 1566 - 1) ^^^ red

theorem no_red_3ap : clear 1566 3 red = true := by
  decide +kernel

theorem no_blue_43ap : clear 1566 43 blue = true := by
  decide +kernel

theorem vdw_w2_3_43_gt_1566_cert :
    clear 1566 3 red = true ∧ clear 1566 43 blue = true :=
  ⟨no_red_3ap, no_blue_43ap⟩

end VdWCert_43_1566
