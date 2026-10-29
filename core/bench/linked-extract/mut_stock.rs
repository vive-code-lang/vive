use std::collections::LinkedList;
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let fields: Vec<u64> = line.unwrap().split_whitespace().map(|n| n.parse().unwrap()).collect();
        let [n, layout, mask, replace, limit] = fields[..] else { panic!("history") };
        let mut list = LinkedList::new();
        for tag in 1..=n {
            let item = Box::new([tag, tag ^ 90]);
            if layout == 1 && tag % 2 == 0 { list.push_front(item) } else { list.push_back(item) }
        }
        if layout == 2 {
            if let Some(front) = list.pop_front() { list.push_back(front) }
        }
        let original: Vec<_> = list.iter().map(|item| (&**item as *const [u64; 2],item[0])).collect();
        let mut events = Vec::new();
        let mut iter = list.iter_mut();
        for i in 0..limit {
            assert_eq!(iter.len(), (n-i) as usize);
            let item = if mask.rotate_right(i as u32) & 1 == 0 { iter.next() } else { iter.next_back() };
            let Some(item) = item else {
                assert!(iter.next().is_none() && iter.next_back().is_none());
                break;
            };
            let old = item[0];
            events.push((1 << 16) | old);
            if replace == 0 {
                item[0] += 256+i;
                item[1] = item[0] ^ 90;
            } else {
                let prior: *const [u64; 2] = &**item;
                *item = Box::new(**item);
                assert_ne!(prior, &**item);
            }
        }
        let visited = events.len();
        assert_eq!(iter.len(), n as usize-visited);
        let visited_keys = events.clone();
        events.push((2 << 16) | visited as u64);
        for ((addr, tag),item) in original.into_iter().zip(list) {
            let replaced = replace != 0 && visited_keys.contains(&((1 << 16) | tag));
            assert_eq!(addr == &*item, !replaced);
            assert_eq!(item[0] ^ 90,item[1]);
            events.push((4 << 16) | item[0]);
        }
        println!("{}",events.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    }
}
