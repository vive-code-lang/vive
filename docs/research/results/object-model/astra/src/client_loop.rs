extern crate dep_loop;
#[no_mangle]
#[inline(never)]
pub fn loop_plain(x:u64)->u64 { dep_loop::rounds(&x,&3) }
#[no_mangle]
#[inline(never)]
pub fn loop_hinted(x:u64)->u64 { dep_loop::rounds_hinted(&x,&3) }
fn main() {
    let x=std::hint::black_box(25);
    let result=[loop_plain(x),loop_hinted(x)];
    assert_eq!(result,[22118694;2]);
    println!("{result:?}");
}
