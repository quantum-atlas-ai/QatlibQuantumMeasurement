module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Tables I and II in the two-spin protocol

The exchange wait acts as a swap up to phase. In the original frame
each two-readout record is a pair of one-spin effects. The first
sequence contributes two probabilities. The next two each give
one population. The last twelve give signed differences.
-/

open Matrix Complex
open scoped Kronecker

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

noncomputable section

local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ
local notation "T" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def edgeUp : Q := !![1,0;0,0]
def edgeDown : Q := !![0,0;0,1]
def edgeX : Q := !![0,1;1,0]
def edgeY : Q := !![0,-I;I,0]

/-- Expectation of the two local effects, allowing a signed second effect. -/
def pairRead (ρ : T) (A B : Q) : ℂ := (ρ * (A ⊗ₖ B)).trace

/-- Table I after pulling each effect back through the swap and global
rotations. Slots 0 and 1 are the two outputs of sequence 1. Slots 2 and
3 are the indicated outputs of sequences 2 and 3. -/
def tableI (ρ : T) : Fin 16 → ℂ :=
  let U := edgeUp
  let D := edgeDown
  let X := edgeX
  let Y := edgeY
  let L := (1/2:ℂ) • (1-X)
  let H := (1/2:ℂ) • (1+Y)
  ![pairRead ρ U U, pairRead ρ U D, pairRead ρ D U, pairRead ρ D D,
    pairRead ρ U (-X), pairRead ρ U Y, pairRead ρ (-X) U, pairRead ρ Y U,
    pairRead ρ X D, pairRead ρ Y D, pairRead ρ D X, pairRead ρ D Y,
    pairRead ρ L (-X), pairRead ρ H Y, pairRead ρ L Y, pairRead ρ H (-X)]

/-- Entries of Table II in the order ↑↑, ↑↓, ↓↑, ↓↓. -/
def tableIIWith (yA : ℂ) (p : Fin 16 → ℂ) : T :=
  let x := -p 4 + p 10
  let y := yA
  let xx := 2*p 12 + x
  let yy := 2*p 13 - y
  let xy := -2*p 14 + y
  let yx := -2*p 15 - x
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    !![p 0, (-p 4-I*p 5)/2, (-p 6-I*p 7)/2, (xx-yy-I*xy-I*yx)/4;
       (-p 4+I*p 5)/2, p 1, (xx+yy+I*xy-I*yx)/4, (p 8-I*p 9)/2;
       (-p 6+I*p 7)/2, (xx+yy-I*xy+I*yx)/4, p 2, (p 10-I*p 11)/2;
       (xx-yy+I*xy+I*yx)/4, (p 8+I*p 9)/2, (p 10+I*p 11)/2, p 3]
  let e : Fin 2 × Fin 2 → Fin 4 := fun s => ![![0,1],![2,3]] s.1 s.2
  M.submatrix e e

/-- Table II with the printed final line. -/
def tableII (p : Fin 16 → ℂ) : T := tableIIWith (p 5 - p 11) p

/-- Table II with the final sign corrected. -/
def correctedTable (p : Fin 16 → ℂ) : T := tableIIWith (p 5 + p 11) p

end
end QatlibQuantumMeasurement.Papers.EdgeBlock08
