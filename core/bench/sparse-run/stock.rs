use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let args: Vec<usize> = line.unwrap().split_whitespace().map(|s| s.parse().unwrap()).collect();
        let [cap, mask, first, stop, dest] = args[..] else { panic!() };
        let mut slots: Vec<_> = (0..cap).map(|i| {
            (mask & (1 << i) != 0).then(|| Box::new([i + 1, (i + 1) ^ 90]))
        }).collect();
        let originals: Vec<_> = slots.iter().flatten().map(|x| (x[0],x.as_ptr())).collect();
        let valid = first <= stop && stop <= cap && dest <= cap && stop - first <= cap - dest
            && (first..stop).all(|i| slots[i].is_some())
            && (dest..dest + (stop - first)).all(|i| (first..stop).contains(&i) || slots[i].is_none());
        if valid && dest != first {
            if first < dest {
                for i in (first..stop).rev() {
                    slots[dest + (i - first)] = slots[i].take();
                }
            } else {
                for i in first..stop {
                    slots[dest + (i - first)] = slots[i].take();
                }
            }
        }
        print!("{}", originals.len() << 1 | usize::from(valid));
        for item in slots {
            if let Some(item) = item {
                assert_eq!(item.as_ptr(), originals.iter().find(|p| p.0 == item[0]).unwrap().1);
                print!(" {}", item[0]);
            } else {
                print!(" 0");
            }
        }
        println!();
    }
}
