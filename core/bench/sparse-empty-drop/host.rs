#![allow(dead_code, non_snake_case)]
mod api { include!(env!("VIVE_HOST_OWNED_API")); }
use api::*;
use host_owned_example as host;

fn accepted<T,E,I>(result: Call<T,E,I>) -> T {
    match result { Call::Success(v) => v, _ => panic!("unexpected refusal") }
}
fn main() {
    let mut cases=0;
    let mut retired=0;
    for cap in [0u64,1,8,64] {
        for n in [0u64,1,3,8] {
            for cut in [0,n/2,n] {
                let (mut q,_)=accepted(Queue::new(cap));
                for id in 0..n { accepted(q.push(host::value(id))); }
                for id in 0..cut {
                    let (value,)=accepted(q.pop());
                    host::check(&value,id);
                    drop(value);
                }
                drop(q);
                let expected:Vec<_>=(0..cut).chain((cut..n).rev()).collect();
                assert_eq!(host::take_drop_ids(),expected);
                cases+=1;retired+=n;
            }
        }
    }
    assert_eq!(host::drop_count() as u64,retired);
    println!("{cases} generated owning histories, {retired} original String/Vec drops in order");
}
