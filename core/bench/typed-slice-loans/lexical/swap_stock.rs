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

fn nested(cells: &mut [Item], outer: usize, cut: usize, j: usize, mode: u64) -> u64 {
    let Some((left,right)) = cells.split_at_mut_checked(outer) else {return 1};
    let child = if mode & 1 == 0 {left} else {right};
    match mode >> 1 {
        action @ 0..=2 => {
            let Some((a,b))=child.split_at_mut_checked(cut) else {return 2};
            a.reverse();
            match action {
                0 => b.reverse(),
                1 => if !swap(b,0,j) {return 3},
                _ => {
                    let Some((x,y))=b.split_at_mut_checked(j) else {return 4};
                    x.reverse();
                    y.reverse();
                }
            }
        }
        3 | 4 => {
            if cut>child.len() {return 2}
            if mode >> 1 == 3 {child.rotate_left(cut)} else {child.rotate_right(cut)}
        }
        action => {
            let pair=if action==5 {child.split_first_mut()} else {child.split_last_mut()};
            let Some((one,rest))=pair else {return 2};
            rest.reverse();
            if !swap(std::slice::from_mut(one),0,j) {return 5}
        }
    }
    0
}

fn main() {
    let operation=std::env::args().nth(1);
    let direct = operation.as_deref() == Some("reverse");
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
        } else if operation.as_deref()==Some("nested") {
            nested(&mut cells,a[0] as usize,a[1] as usize,a[2] as usize,a[3] >> 3)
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
