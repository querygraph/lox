//! Signed arithmetic on two's complement words. `different` compares the
//! signs of the operands. `changed` compares the result to the left operand.
//! Division and remainder have the same representability requirement.

//% #[total]
//@ ensures result ==> different || !changed
//@ ensures different || !changed ==> result
pub fn fits_sum(different: bool, changed: bool) -> bool
//% ensures exact { result ≡ true ↔ (different ≡ true) ⊎ (changed ≡ false) }
{
    different || !changed
}

//% #[total]
//@ ensures result ==> !different || !changed
//@ ensures !different || !changed ==> result
pub fn fits_difference(different: bool, changed: bool) -> bool
//% ensures exact { result ≡ true ↔ (different ≡ false) ⊎ (changed ≡ false) }
{
    !different || !changed
}

//% #[total]
//@ ensures result ==> nonzero
//@ ensures minimum && minus_one ==> !result
//@ ensures nonzero && (!minimum || !minus_one) ==> result
pub fn valid_quotient(nonzero: bool, minimum: bool, minus_one: bool) -> bool
//% ensures exact { result ≡ true ↔ (nonzero ≡ true) × ((minimum ≡ false) ⊎ (minus_one ≡ false)) }
{
    nonzero && (!minimum || !minus_one)
}
