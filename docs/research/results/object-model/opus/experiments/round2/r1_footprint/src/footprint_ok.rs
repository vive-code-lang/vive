// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Round 2 R1 (Rust, accepted): mutation behind a handle field, and inline interior mutability, during a shared borrow.
use std::cell::Cell;
use std::rc::Rc;
struct Holder { count: u64, cell: Rc<Cell<u64>> }
struct Inline { count: Cell<u64> }
#[inline(never)]
fn observe(h: &Holder, cb: &dyn Fn()) -> [u64; 4] {
    let a = h.count; let b = h.cell.get(); cb(); [a, b, h.count, h.cell.get()]
}
#[inline(never)]
fn observe_inline(h: &Inline, cb: &dyn Fn()) -> [u64; 2] {
    let a = h.count.get(); cb(); [a, h.count.get()]
}
fn main() {
    let h = Holder { count: 1, cell: Rc::new(Cell::new(10)) };
    let alias = Rc::clone(&h.cell);
    println!("deep {:?}", observe(&h, &|| alias.set(alias.get() + 1)));
    let i = Inline { count: Cell::new(1) };
    println!("interior {:?}", observe_inline(&i, &|| i.count.set(i.count.get() + 1)));
}
