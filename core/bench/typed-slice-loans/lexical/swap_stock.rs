use std::io::{self, BufRead};

struct Item(Box<[u64; 2]>);

fn swap(child: &mut [Item], i: usize, j: usize) -> bool {
    if i >= child.len() || j >= child.len() { return false; }
    child.swap(i,j);
    true
}

fn edit(cells: &mut [Item], cut: usize, i: usize, j: usize, mode: u64) -> u64 {
    let Some((left,right)) = cells.split_at_mut_checked(cut) else { return 1; };
    if mode == 2 {
        left.reverse();
        right.reverse();
        return 0;
    }
    if mode != 1 && !swap(left,i,j) { return 2; }
    if (mode == 1 || mode == 3) && !swap(right,i,j) { return 3; }
    0
}

fn main() {
    let direct = std::env::args().nth(1).as_deref() == Some("reverse");
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let a: Vec<u64> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let mut cells: Vec<_> = [11,22,33,44].into_iter().map(|t| Item(Box::new([t,t^90]))).collect();
        let ids: Vec<_> = cells.iter().map(|item| (&*item.0) as *const [u64;2]).collect();
        let status = if direct {
            let first = a[0] as usize;
            match first.checked_add(a[1] as usize).and_then(|end| cells.get_mut(first..end)) {
                Some(range) => { range.reverse(); 0 }
                None => 1,
            }
        } else {
            edit(&mut cells,a[0] as usize,a[1] as usize,a[2] as usize,a[3] >> 3)
        };
        let tags: Vec<_> = cells.iter().map(|item| {
            let tag = item.0[0];
            assert_eq!(item.0[1],tag^90);
            assert_eq!(ids[(tag/11-1) as usize],(&*item.0) as *const [u64;2]);
            tag
        }).collect();
        let ordinal = (a[3] & 7) as usize;
        let observed = if ordinal == 4 { status } else { tags[ordinal] };
        println!("{} {} {} {} {}",observed,tags[0],tags[1],tags[2],tags[3]);
    }
}
