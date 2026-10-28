#![forbid(unsafe_code)]
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let fields: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
        let (n,shape,limit,mode) = (fields[0],fields[1],fields[2],fields[3]);
        let mut vec = Vec::<Box<[u64;2]>>::with_capacity(n as usize+2);
        for i in 0..n {
            let tag = match shape { 0 => i, 1 => n-1-i, _ => i & 3 };
            vec.push(Box::new([tag,tag^90]));
        }
        let base = vec.as_ptr() as usize;
        let capacity = vec.capacity();
        let identities: Vec<_> = vec.iter().map(|b| b.as_ptr()).collect();
        let mut i = 0usize;
        vec.retain(|item| {
            assert_eq!(item as *const Box<[u64;2]> as usize, base+i*std::mem::size_of::<Box<[u64;2]>>());
            assert_eq!(item.as_ptr(),identities[i]);
            let step = i as u64; i+=1;
            if step >= limit { return true }
            match mode { 0 => true, 1 => false, 2 => item[0]&1==0, _ => (item[0]+step)&3!=0 }
        });
        assert_eq!(i,n as usize);
        assert_eq!(vec.as_ptr() as usize,base);
        assert_eq!(vec.capacity(),capacity);
        let mut h=7u64;
        for x in [n,capacity as u64,vec.len() as u64,capacity as u64] { h=h.wrapping_mul(33).wrapping_add(x); }
        while let Some(v)=vec.pop() { h=h.wrapping_mul(33).wrapping_add(v[0]); }
        println!("{h}");
    }
}
