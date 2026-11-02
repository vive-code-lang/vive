use std::cmp::Ordering;

#[cfg(vive)]
mod generated { include!(env!("VIVE_ORDER_SOURCE")); }

#[inline]
fn compare(a: &[u8], b: &[u8]) -> Ordering {
    #[cfg(vive)]
    return match generated::evaluate(a,b) {
        Some(0) => Ordering::Less, Some(1) => Ordering::Equal, Some(2) => Ordering::Greater,
        other => panic!("Vive byte comparison refused two complete slices: {other:?}"),
    };
    #[cfg(not(vive))]
    return a.cmp(b);
}
unsafe extern "C" { fn key_start(); fn key_stop(); }
fn main() {
    let tape=std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let mut records=Vec::new();
    let mut rest=tape.as_slice();
    while !rest.is_empty() {
        let (header,next)=rest.split_at(10);
        let n=u32::from_le_bytes(header[2..6].try_into().unwrap()) as usize;
        let m=u32::from_le_bytes(header[6..10].try_into().unwrap()) as usize;
        let (a,next)=next.split_at(n);let (b,next)=next.split_at(m);
        records.push((a,b,header[1]));rest=next;
    }
    let mut values=vec![0u8;records.len()];
    for pass in 0..2 {
        if pass==1 { unsafe { key_start(); } }
        for (out,(a,b,_)) in values.iter_mut().zip(records.iter()) {
            *out=(compare(a,b) as i8+1) as u8;
        }
        if pass==1 { unsafe { key_stop(); } }
        assert!(values.iter().zip(&records).all(|(v,(_,_,expected))|v==expected));
    }
    println!("{} exact original comparisons",records.len());
}
