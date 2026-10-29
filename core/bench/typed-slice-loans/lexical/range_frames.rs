use std::io::{self, BufRead};

fn main() {
    for row in io::stdin().lock().lines() {
        let args: Vec<u64> = row.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        let [kind,n,first,width] = args[..] else { panic!("frame") };
        let mut order: Vec<_> = (0..n).collect();
        let valid = first<=n && width<=n-first;
        if valid { order[first as usize..(first+width) as usize].reverse(); }
        order.reverse();
        print!("{}",u8::from(valid));
        for &i in &order { print!(" {}", if kind==0 { i*5+7 } else { i%4 }); }
        print!(" |");
        if kind!=0 { for &i in &order { print!(" {i}"); } }
        println!();
    }
}
