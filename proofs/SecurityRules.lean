/-
  PandoPM security rules, as a Lean model with proofs.

  This file states the rules PandoPM follows when it hands an email draft to the mail app,
  and proves them. It checks the rules themselves. The app's Swift code is checked against
  the same rules by the masking examples that are published with this file and run on every
  build of the app.

  Checked with Lean 4 alone (no extra libraries): `lean SecurityRules.lean`.
-/

namespace PandoRules

/-! ## Who an email is for -/

/-- PandoPM runs in corporate mode only when the company's configuration profile is installed. -/
inductive Mode where
  | personal
  | corporate
  deriving DecidableEq, Repr

/-- Whether a draft must be masked before it reaches the mail app.
    `domain` is the company email domain from the profile, if there is one.
    A draft goes unmasked only in corporate mode, with a company domain, with at least one
    recipient, and when every recipient's address ends in `@` and the company domain. -/
def mustMask (mode : Mode) (domain : Option String) (recipients : List String) : Bool :=
  match mode, domain with
  | .corporate, some d => recipients.isEmpty || !(recipients.all (fun r => r.endsWith ("@" ++ d)))
  | _, _ => true

/-- In personal mode every email counts as outside, so it is always masked. -/
theorem personal_mode_always_masks (domain : Option String) (recipients : List String) :
    mustMask .personal domain recipients = true := by
  cases domain <;> rfl

/-- Without a company domain from the profile, every email is masked. -/
theorem no_company_domain_always_masks (mode : Mode) (recipients : List String) :
    mustMask mode none recipients = true := by
  cases mode <;> rfl

/-- A draft with no recipients yet is masked. -/
theorem no_recipients_masks (mode : Mode) (domain : Option String) :
    mustMask mode domain [] = true := by
  cases mode <;> cases domain <;> rfl

/-- Email where every recipient is inside the company is never masked. -/
theorem internal_email_never_masked (d : String) (recipients : List String)
    (nonempty : recipients ≠ [])
    (inside : ∀ r ∈ recipients, r.endsWith ("@" ++ d) = true) :
    mustMask .corporate (some d) recipients = false := by
  have all_inside : recipients.all (fun r => r.endsWith ("@" ++ d)) = true :=
    List.all_eq_true.mpr inside
  have not_empty : recipients.isEmpty = false := by
    cases recipients with
    | nil => exact absurd rfl nonempty
    | cons _ _ => rfl
  simp [mustMask, all_inside, not_empty]

/-- Email with even one recipient outside the company is always masked. -/
theorem outside_email_always_masked (d : String) (recipients : List String) (r : String)
    (listed : r ∈ recipients) (outside : r.endsWith ("@" ++ d) = false) :
    mustMask .corporate (some d) recipients = true := by
  have not_all : recipients.all (fun r => r.endsWith ("@" ++ d)) = false := by
    cases h : recipients.all (fun r => r.endsWith ("@" ++ d)) with
    | false => rfl
    | true =>
      have := List.all_eq_true.mp h r listed
      simp [outside] at this
  simp [mustMask, not_all]

/-! ## What is masked -/

/-- A piece of text the rules look at: a run of digits of some length, or a number written
    as a date, a time or a phone number with separators. -/
inductive Token where
  | digits (count : Nat)
  | date
  | time
  | phone
  deriving DecidableEq, Repr

/-- A masking rule: the digit counts it masks, and its place in the order. Lower runs first. -/
structure Rule where
  name : String
  order : Nat
  masks : Nat → Bool

def cardNumber : Rule := ⟨"Card number", 1, fun n => n == 16⟩
def socialSecurityNumber : Rule := ⟨"Social Security number", 2, fun n => n == 9⟩
def accountNumber : Rule := ⟨"Account number", 3, fun n => decide (4 ≤ n) && decide (n ≤ 10)⟩

/-- The masking rules, in the order they run. -/
def maskingRules : List Rule := [cardNumber, socialSecurityNumber, accountNumber]

/-- Dates, times and phone numbers are found before any masking rule runs. Their place in the order. -/
def exemptionOrder : Nat := 0

/-- The rule that masks a token, if any: exemptions first, then the first masking rule in order. -/
def ruleFor : Token → Option String
  | .digits n => (maskingRules.find? (fun r => r.masks n)).map (·.name)
  | .date => none
  | .time => none
  | .phone => none

/-- Exemptions run before every masking rule. -/
theorem exemptions_run_first : ∀ r ∈ maskingRules, exemptionOrder < r.order := by
  decide

/-- No two masking rules share a place in the order, so the order is never ambiguous. -/
theorem masking_order_is_strict : (maskingRules.map (·.order)) = [1, 2, 3] := by
  rfl

/-- Dates, times and phone numbers are never masked. -/
theorem dates_times_and_phones_never_masked :
    ruleFor .date = none ∧ ruleFor .time = none ∧ ruleFor .phone = none :=
  ⟨rfl, rfl, rfl⟩

/-- Sixteen digits are masked as a card number, not as anything else. -/
theorem sixteen_digits_are_a_card : ruleFor (.digits 16) = some "Card number" := rfl

/-- Nine digits are masked as a Social Security number, before the account rule can claim them. -/
theorem nine_digits_are_a_social_security_number :
    ruleFor (.digits 9) = some "Social Security number" := rfl

/-- Four to ten digits other than nine are masked as an account number. That includes a bare
    four-digit year. -/
theorem four_to_ten_digits_are_an_account (n : Nat) (low : 4 ≤ n) (high : n ≤ 10) (not_nine : n ≠ 9) :
    ruleFor (.digits n) = some "Account number" := by
  have h16 : (n == 16) = false := by simp <;> omega
  have h9 : (n == 9) = false := by simp <;> omega
  simp [ruleFor, maskingRules, List.find?, cardNumber, socialSecurityNumber, accountNumber, h16, h9, low, high] <;> omega

/-- Up to twenty digits, checked count by count. -/
theorem masked_counts_up_to_twenty :
    ∀ n, n < 21 → ((ruleFor (.digits n)).isSome = true ↔ (4 ≤ n ∧ n ≤ 10) ∨ n = 16) := by
  decide

/-- Runs longer than twenty digits match no masking rule. -/
theorem long_runs_match_no_rule (n : Nat) (long : 20 < n) : ruleFor (.digits n) = none := by
  have h16 : (n == 16) = false := by simp <;> omega
  have h9 : (n == 9) = false := by simp <;> omega
  have h10 : ¬ n ≤ 10 := by omega
  simp [ruleFor, maskingRules, List.find?, cardNumber, socialSecurityNumber, accountNumber, h16, h9, h10]

/-- Exactly the digit counts 4 to 10 and 16 are masked. Shorter, longer and in-between runs are not. -/
theorem masked_counts (n : Nat) :
    (ruleFor (.digits n)).isSome = true ↔ (4 ≤ n ∧ n ≤ 10) ∨ n = 16 := by
  by_cases small : n < 21
  · exact masked_counts_up_to_twenty n small
  · rw [long_runs_match_no_rule n (by omega)]
    simp <;> omega

/-! ## How a number is masked -/

/-- Hides every digit but the last two. `none` is a hidden digit. -/
def hide (ds : List Nat) : List (Option Nat) :=
  (ds.take (ds.length - 2)).map (fun _ => none) ++ (ds.drop (ds.length - 2)).map some

/-- Masking keeps the number's length, so the text around it doesn't move. -/
theorem hide_keeps_length (ds : List Nat) : (hide ds).length = ds.length := by
  simp [hide] <;> omega

theorem hidden_digits_show_nothing (l : List Nat) :
    (l.map (fun _ => (none : Option Nat))).filterMap id = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp

theorem shown_digits_show_themselves (l : List Nat) : (l.map some).filterMap id = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- Only the last two digits stay visible. -/
theorem hide_shows_last_two (ds : List Nat) (h : 2 ≤ ds.length) :
    (hide ds).filterMap id = ds.drop (ds.length - 2) ∧ (ds.drop (ds.length - 2)).length = 2 := by
  constructor
  · simp only [hide, List.filterMap_append, hidden_digits_show_nothing, shown_digits_show_themselves, List.nil_append]
  · simp <;> omega

end PandoRules
