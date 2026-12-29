//! Local C++ lifetime checks shared by the concrete interpreter and
//! proof-producing frontend. Allocation identities are supplied by the frame.

//% #[total]
//@ ensures result ==> present && live && generation
//@ ensures present && live && generation ==> result
pub fn valid_access(present: bool, live: bool, generation: bool) -> bool
//% ensures exact { result ≡ true ↔ (present ≡ true) × (live ≡ true) × (generation ≡ true) }
{
    present && live && generation
}

//% #[total]
//@ ensures result ==> dynamic && live && paired
//@ ensures dynamic && live && paired ==> result
pub fn valid_delete(dynamic: bool, live: bool, paired: bool) -> bool
//% ensures exact { result ≡ true ↔ (dynamic ≡ true) × (live ≡ true) × (paired ≡ true) }
{
    dynamic && live && paired
}

//% #[total]
//@ ensures deleted ==> !result
//@ ensures result ==> live && !deleted
//@ ensures live && !deleted ==> result
pub fn after_delete(live: bool, deleted: bool) -> bool
//% ensures exact { result ≡ true ↔ (live ≡ true) × (deleted ≡ false) }
{
    live && !deleted
}
