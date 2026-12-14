/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.EncodingBits

namespace SPLP.RationalProgram

/-- A finite rational arithmetic expression with only the constants 0 and 1.
Order operations count as one extra step, so the work also bounds arithmetic
work when comparisons are free. There is no arbitrary-rational literal node. -/
inductive Expr where
  | zero | one
  | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr) | div (a b : Expr)
  | neg (a : Expr) | abs (a : Expr)
  | min (a b : Expr) | max (a b : Expr)

namespace Expr

def value : Expr → ℚ
  | zero => 0 | one => 1
  | add a b => value a+value b | sub a b => value a-value b
  | mul a b => value a*value b | div a b => value a/value b
  | neg a => -value a | abs a => |value a|
  | min a b => Min.min (value a) (value b) | max a b => Max.max (value a) (value b)

def work : Expr → ℕ
  | zero => 0 | one => 0
  | add a b | sub a b | mul a b | div a b | min a b | max a b => work a+work b+1
  | neg a | abs a => work a+1

/-- Every division actually performed has a nonzero denominator. -/
def Valid : Expr → Prop
  | zero | one => True
  | add a b | sub a b | mul a b | min a b | max a b => Valid a ∧ Valid b
  | div a b => Valid a ∧ Valid b ∧ value b ≠ 0
  | neg a | abs a => Valid a

def real (e : Expr) : ℝ := (e.value : ℝ)

@[simp] theorem real_zero : real zero=0 := by simp [real,value]
@[simp] theorem real_one : real one=1 := by simp [real,value]
@[simp] theorem real_add (a b : Expr) : real (add a b)=real a+real b := by simp [real,value]
@[simp] theorem real_sub (a b : Expr) : real (sub a b)=real a-real b := by simp [real,value]
@[simp] theorem real_mul (a b : Expr) : real (mul a b)=real a*real b := by simp [real,value]
@[simp] theorem real_div (a b : Expr) : real (div a b)=real a/real b := by simp [real,value]
@[simp] theorem real_neg (a : Expr) : real (neg a)=-real a := by simp [real,value]
@[simp] theorem real_abs (a : Expr) : real (abs a)=|real a| := by simp [real,value]
@[simp] theorem real_min (a b : Expr) : real (min a b)=Min.min (real a) (real b) := by simp [real,value]
@[simp] theorem real_max (a b : Expr) : real (max a b)=Max.max (real a) (real b) := by simp [real,value]

theorem value_ne_zero {e : Expr} (h : e.real ≠ 0) : e.value ≠ 0 := by
  intro he
  exact h (by simp [real,he])

def nat : ℕ → Expr
  | 0 => zero
  | n+1 => add (nat n) one

@[simp] theorem value_nat (n : ℕ) : (nat n).value=(n : ℚ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nat,value,ih]

@[simp] theorem real_nat (n : ℕ) : (nat n).real=(n : ℝ) := by simp [real]
@[simp] theorem work_nat (n : ℕ) : (nat n).work=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nat,work,ih]

@[simp] theorem valid_nat (n : ℕ) : (nat n).Valid := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,trivial⟩

def pow (a : Expr) : ℕ → Expr
  | 0 => one
  | n+1 => mul (pow a n) a

@[simp] theorem value_pow (a : Expr) (n : ℕ) : (pow a n).value=a.value^n := by
  induction n with
  | zero => simp [pow,value]
  | succ n ih => simp [pow,value,ih,pow_succ]

@[simp] theorem real_pow (a : Expr) (n : ℕ) : (pow a n).real=a.real^n := by simp [real]
@[simp] theorem work_pow (a : Expr) (n : ℕ) : (pow a n).work=n*(a.work+1) := by
  induction n with
  | zero => simp [pow,work]
  | succ n ih => simp only [pow,work,ih];ring

theorem valid_pow {a : Expr} (ha : a.Valid) (n : ℕ) : (pow a n).Valid := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,ha⟩

def sum : List Expr → Expr
  | [] => zero | a::l => add a (sum l)

def prod : List Expr → Expr
  | [] => one | a::l => mul a (prod l)

def maxs : List Expr → Expr
  | [] => zero | a::l => max a (maxs l)

def mins : List Expr → Expr
  | [] => one | a::l => min a (mins l)

@[simp] theorem real_sum (l : List Expr) : (sum l).real=(l.map real).sum := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp [sum,ih]

@[simp] theorem real_prod (l : List Expr) : (prod l).real=(l.map real).prod := by
  induction l with
  | nil => simp [prod]
  | cons a l ih => simp [prod,ih]

theorem valid_list (l : List Expr) (hl : ∀ e ∈ l, e.Valid) :
    (sum l).Valid ∧ (prod l).Valid ∧ (maxs l).Valid ∧ (mins l).Valid := by
  induction l with
  | nil => exact ⟨trivial,trivial,trivial,trivial⟩
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨hs,hp,hM,hm⟩ := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    exact ⟨⟨ha,hs⟩,⟨ha,hp⟩,⟨ha,hM⟩,⟨ha,hm⟩⟩

theorem work_list (l : List Expr) (B : ℕ) (hl : ∀ e ∈ l, e.work ≤ B) :
    (sum l).work ≤ l.length*(B+1) ∧ (prod l).work ≤ l.length*(B+1) ∧
    (maxs l).work ≤ l.length*(B+1) ∧ (mins l).work ≤ l.length*(B+1) := by
  induction l with
  | nil => simp [sum,prod,maxs,mins,work]
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨hs,hp,hM,hm⟩ := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    simp only [sum,prod,maxs,mins,work,List.length_cons]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

end Expr
end SPLP.RationalProgram
