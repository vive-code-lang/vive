extern crate dep;
#[no_mangle]
#[inline(never)]
pub fn probe_plain(x:u64)->u64 { dep::plain(&x,&17) }
#[no_mangle]
#[inline(never)]
pub fn probe_hinted(x:u64)->u64 { dep::hinted(&x,&17) }
#[no_mangle]
#[inline(never)]
pub fn probe_generic(x:u64)->u64 { dep::generic(x,17) }
#[no_mangle]
#[inline(never)]
pub fn probe_stable(x:u64)->u64 { dep::stable_ref(&x,&17) }
#[no_mangle]
#[inline(never)]
pub fn probe_indirect(f:fn(&u64,&u64)->u64,x:u64)->u64 { f(&x,&17) }
fn main() {
    let x=std::hint::black_box(25);
    let f=std::hint::black_box(dep::plain as fn(&u64,&u64)->u64);
    let ys=[probe_plain(x),probe_hinted(x),probe_generic(x),probe_stable(x),probe_indirect(f,x)];
    assert_eq!(ys,[42;5]); println!("{ys:?}");
}
