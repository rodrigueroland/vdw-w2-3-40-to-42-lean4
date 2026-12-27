/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 40) > 1458` (`w(2; 3, 40) >= 1459`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_40_1458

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

def red : Nat := 0x1000000001000402000180000200000000102003000000c000000040002000082004200000424100000000040000d0000002009440000010008800200104c0000800040020000000004002200000000108000000002000000051000024020000a0000000040808040008000100010100010008020000000050880000840400000020009000008100800400002200004801000100000080000a000c001000800000020510000000008000010110000000002200002020

def blue : Nat := (2 ^ 1458 - 1) ^^^ red

theorem no_red_3ap : clear 1458 3 red = true := by
  decide +kernel

theorem no_blue_40ap : clear 1458 40 blue = true := by
  decide +kernel

theorem vdw_w2_3_40_gt_1458_cert :
    clear 1458 3 red = true ∧ clear 1458 40 blue = true :=
  ⟨no_red_3ap, no_blue_40ap⟩

end VdWCert_40_1458
