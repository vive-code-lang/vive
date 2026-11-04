use std::{marker::PhantomPinned,pin::Pin};
struct Stable { x:u64, _p:PhantomPinned }
fn main() {
    let p=Box::pin(Stable{x:7,_p:PhantomPinned});
    let _:Box<Stable>=Pin::into_inner(p);
}
