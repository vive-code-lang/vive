include!("original/churn_stock.rs");

#[no_mangle]
pub extern "C" fn churn_history(mode: u64, n: u64, rounds: u64, seed: u64, out: &mut u64) -> bool {
    if mode > 2 { return false; }
    let (value, attempts) = churn(n, rounds, Policy { mode, seed });
    if attempts != 0 { return false; }
    *out = value;
    true
}
