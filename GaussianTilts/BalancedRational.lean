module
public import GaussianTilts.Additional

@[expose] public section

/-! Rational majorants from polynomial differential inequalities. -/

open Real
noncomputable section
namespace GaussianTilts.Paper.Balanced.Rational

def rOdd (x : ℝ) :=
  x * (0.066667 +
    0.122714 / (1+0.039165*x^2) +
    0.810621 / (1+0.405278*x^2))

def dOdd (x : ℝ) :=
  (0.066667 +
    0.122714 * (1-0.039165*x^2) / (1+0.039165*x^2)^2 +
    0.810621 * (1-0.405278*x^2) / (1+0.405278*x^2)^2)

def rEven (x : ℝ) :=
  2*x * (0.068129 +
    0.125149 / (1+0.043593*x^2)^2 +
    0.130156 / (1+0.162664*x^2)^2 +
    0.116903 / (1+0.290318*x^2)^2 +
    0.059666 / (1+0.381578*x^2)^2)

def dEven (x : ℝ) :=
  2 * (0.068129 +
    0.125149 * (1-3*0.043593*x^2) / (1+0.043593*x^2)^3 +
    0.130156 * (1-3*0.162664*x^2) / (1+0.162664*x^2)^3 +
    0.116903 * (1-3*0.290318*x^2) / (1+0.290318*x^2)^3 +
    0.059666 * (1-3*0.381578*x^2) / (1+0.381578*x^2)^3)

def upper (x : ℝ) :=
  x^2 * (0.068129 +
    0.125149 / (1+0.043593*x^2) +
    0.130156 / (1+0.162664*x^2) +
    0.116903 / (1+0.290318*x^2) +
    0.059666 / (1+0.381578*x^2))

set_option maxHeartbeats 4000000 in
theorem odd_eq (x : ℝ) : 0 ≤ dOdd x + rOdd x ^2 - 1 := by
  unfold dOdd rOdd
  have h0 : 0 < 1+0.039165*x^2 := by positivity
  have h1 : 0 < 1+0.405278*x^2 := by positivity
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 4000000 in
theorem even_eq (x : ℝ) : 0 ≤ dEven x + rEven x ^2 - 1 := by
  unfold dEven rEven
  have h0 : 0 < 1+0.043593*x^2 := by positivity
  have h1 : 0 < 1+0.162664*x^2 := by positivity
  have h2 : 0 < 1+0.290318*x^2 := by positivity
  have h3 : 0 < 1+0.381578*x^2 := by positivity
  field_simp
  ring_nf
  positivity

end GaussianTilts.Paper.Balanced.Rational
