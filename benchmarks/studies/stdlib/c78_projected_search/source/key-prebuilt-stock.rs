type Rows=Vec<Box<[u64]>>;
#[no_mangle]
pub extern "C" fn prepare_query(n:usize)->*mut Rows {
    let rows=(0..n).map(|i| Box::from([4*(i as u64/4),i as u64])).collect();
    Box::into_raw(Box::new(rows))
}
#[no_mangle]
pub extern "C" fn run_query(rows:&Rows, needle:u64)->u64 {
    match rows.binary_search_by_key(&needle,|resident|resident[0]>>1) {
        Ok(i)=>2*i as u64+1, Err(i)=>2*i as u64
    }
}
#[no_mangle]
pub unsafe extern "C" fn drop_query(rows:*mut Rows) { drop(Box::from_raw(rows)); }
