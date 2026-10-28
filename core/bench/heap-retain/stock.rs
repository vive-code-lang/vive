use std::collections::BinaryHeap;
use std::io::{self, BufRead};

fn csv(values: &[u64]) -> String {
    values.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
}

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<u64> = line.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        let (n, shape, limit, mode) = (args[0], args[1], args[2], args[3]);
        let mut heap = BinaryHeap::<Box<[u64]>>::with_capacity(n as usize + 2);
        for i in 0..n {
            let id = match shape { 0 => i, 1 => n-1-i, _ => i & 3 };
            heap.push(Box::from([id,id^90]));
        }
        let initial: Vec<_> = heap.as_slice().iter().map(|v| v[0]).collect();
        let cap = heap.capacity() as u64;
        let mut visited = Vec::new();
        heap.retain(|v| {
            let i = visited.len() as u64;
            if i == limit { return true }
            let id = v[0];
            visited.push(id);
            match mode { 0 => true, 1 => false, 2 => id & 1 == 0, _ => (id+i)&3 != 0 }
        });
        assert_eq!(heap.capacity() as u64, cap);
        let mut h = 7u64;
        for v in [n,cap,heap.len() as u64,cap] {
            h = h.wrapping_mul(33).wrapping_add(v);
        }
        while let Some(v) = heap.pop() { h = h.wrapping_mul(33).wrapping_add(v[0]); }
        println!("{h}|{}|{}", csv(&initial), csv(&visited));
    }
}
