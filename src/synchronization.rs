//! Two-thread litmus predicates. Each atomic object has one store after
//! initialization and one load. No fences or read-modify-write operations.

//% #[total]
//@ ensures result ==> release && acquire && reads_store
//@ ensures release && acquire && reads_store ==> result
pub fn synchronizes(release: bool, acquire: bool, reads_store: bool) -> bool
//% ensures exact { result ≡ true ↔ (release ≡ true) × (acquire ≡ true) × (reads_store ≡ true) }
{
    release && acquire && reads_store
}

//% #[total]
//@ ensures result ==> ordered && !observed
//@ ensures ordered && !observed ==> result
pub fn incoherent(ordered: bool, observed: bool) -> bool
//% ensures exact { result ≡ true ↔ (ordered ≡ true) × (observed ≡ false) }
{
    ordered && !observed
}

//% #[total]
//@ ensures result ==> accessed && !before && !after
//@ ensures accessed && !before && !after ==> result
pub fn races(accessed: bool, before: bool, after: bool) -> bool
//% ensures exact { result ≡ true ↔ (accessed ≡ true) × (before ≡ false) × (after ≡ false) }
{
    accessed && !before && !after
}
