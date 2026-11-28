---
title: PandoPM security rules
---

# Security rules

These are the rules PandoPM follows to keep your information safe, in plain words. The same text is in the app, under Settings > Privacy, and you can email it to a reviewer from there.

Some rules are about how email is masked. Those are also written as a small model in [Lean](https://lean-lang.org), a language for mathematical proofs. Each one is proved there, and the proofs are checked every time the app is built. The app's own code is checked against the same rules by masking examples that also run on every build.

## Your projects stay on this Mac

PandoPM keeps every project as files in a folder you choose on this Mac. It has no network access, no account and no analytics. It never sends anything to a PandoPM server, because there is none.

Checked by the app's tests.

## Email outside the company is masked

When you email a report, PandoPM hands a draft to your mail app and never sends mail itself. If any recipient is outside the company, card numbers, Social Security numbers and account numbers are masked before the draft opens.

Proved in Lean: `outside_email_always_masked`, `no_recipients_masks`, `no_company_domain_always_masks`.

## Email inside the company is not masked

On a company Mac, a draft whose recipients are all at the company's email domain goes unmasked.

Proved in Lean: `internal_email_never_masked`.

## On a personal Mac, every email is masked

Without the company's configuration profile, PandoPM runs in personal mode and treats every email as going outside.

Proved in Lean: `personal_mode_always_masks`.

## What is masked, and in what order

Dates, times and phone numbers are found first and never masked. Then card numbers (16 digits), Social Security numbers (9 digits) and account numbers (4 to 10 digits, including a bare four-digit year) are masked, in that order, so no number is claimed twice. Your company can add its own rules.

Proved in Lean: `exemptions_run_first`, `masking_order_is_strict`, `dates_times_and_phones_never_masked`, `sixteen_digits_are_a_card`, `nine_digits_are_a_social_security_number`, `four_to_ten_digits_are_an_account`, `masked_counts`.

## Only the last two digits show

A masked number keeps its length and shows only its last two digits, so 12345678 becomes ••••••78.

Proved in Lean: `hide_keeps_length`, `hide_shows_last_two`.

## Company settings come only from IT

The company email domain, extra masking rules and the backup folder are read only from the configuration profile your company installs. A setting changed on the Mac itself is ignored.

Checked by the app's tests.

## Company projects stay on company Macs

A project created on a company Mac won't open in personal mode.

Checked by the app's tests.

## Backups go only to your company OneDrive folder

On a company Mac, PandoPM writes a copy of each project to the OneDrive folder your company sets. It only writes files; the OneDrive app uploads them. Live projects are never kept in a synced folder, so a sync can't damage them.

Checked by the app's tests.

## Feedback goes through your browser

Report a Problem and Suggest an Idea open a filled-in GitHub form in your web browser. PandoPM adds only its version, the macOS version, the kind of Mac and the mode, never document content. In what you type, it masks card, Social Security and account numbers and removes email addresses, home folder paths and the company name, then shows you the exact text. Crash reports from macOS stay on this Mac until you choose to report one. Nothing is sent until you press Submit on GitHub. Your company can turn feedback off.

Checked by the app's tests.

## The proofs

[SecurityRules.lean](proofs/SecurityRules.lean) holds the model and every proof. It uses the Lean version named in [lean-toolchain](proofs/lean-toolchain). To check it yourself, install Lean and run `lean SecurityRules.lean` in that folder. No output means every proof holds.
