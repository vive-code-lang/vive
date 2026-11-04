use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};

static CLONES: AtomicUsize = AtomicUsize::new(0);
static DROPS: AtomicUsize = AtomicUsize::new(0);
#[derive(Copy)]
struct Bits(u64);
impl Clone for Bits {
    fn clone(&self) -> Self { CLONES.fetch_add(1, Ordering::Relaxed); Bits(self.0) }
}
struct Owner(u64);
impl Drop for Owner {
    fn drop(&mut self) { DROPS.fetch_add(1, Ordering::Relaxed); }
}
#[inline(never)]
fn consume(x: Owner) -> u64 { x.0 }

#[no_mangle]
pub extern "C" fn add_value(a: u64, b: u64) -> u64 { a.wrapping_add(b) }
#[no_mangle]
pub fn add_borrow(a: &u64, b: &u64) -> u64 { a.wrapping_add(*b) }
#[no_mangle]
pub fn compare_borrow(a: &u64, expected: *const u64) -> bool {
    std::ptr::eq(a, expected)
}
#[no_mangle]
pub fn compare_local_copy(a: u64, expected: *const u64) -> bool {
    std::ptr::eq(&a, expected)
}
#[no_mangle]
pub fn address_then_read(a: u64) -> u64 { let p = &a; *p }
extern "C" { fn synchronous_observer(p: *const u64) -> u64; }
#[no_mangle]
pub extern "C" fn address_to_observer(a: u64) -> u64 {
    unsafe { synchronous_observer(&a) }
}
#[no_mangle]
pub fn read_through_callback(a: &Cell<u64>, callback: fn()) -> (u64,u64) {
    let before = a.get(); callback(); (before, a.get())
}
thread_local! { static CELL: Cell<u64> = const { Cell::new(7) }; }
fn mutate_cell() { CELL.with(|c| c.set(8)); }
fn returned_borrow(a: &u64) -> &u64 { a }

fn main() {
    let a = Bits(17); let b = a;
    assert_eq!((a.0,b.0,CLONES.load(Ordering::Relaxed)), (17,17,0));
    let c = a.clone(); assert_eq!(c.0,17);
    let o = Owner(23); let moved = o; assert_eq!(consume(moved),23);
    std::mem::forget(Owner(29));
    println!("Copy assignment calls Clone: 0; explicit Clone: {}; moved owner drops: {} (forgotten owner: 0)", CLONES.load(Ordering::Relaxed),DROPS.load(Ordering::Relaxed));
    let n = std::hint::black_box(41u64);
    assert!(compare_borrow(&n,&n));
    assert!(!compare_local_copy(n,&n));
    assert_eq!(address_then_read(n),n);
    assert_eq!(address_to_observer(n),n);
    assert!(std::ptr::eq(returned_borrow(&n),&n));
    println!("borrowed identity=true; independent local-copy identity=false; local address-read=41; observer=41; returned borrow identity=true");
    CELL.with(|c| {
        let result = read_through_callback(c,mutate_cell);
        assert_eq!(result,(7,8));
        println!("shared Cell across synchronous callback={result:?}");
    });
}
