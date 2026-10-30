#![allow(dead_code, non_snake_case)]

mod api { include!(env!("VIVE_HOST_OWNED_API")); }
use api::{Call, Words};

fn accepted<T, E, I>(outcome: Call<T, E, I>) -> T {
    match outcome { Call::Success(value) => value, _ => panic!("unexpected owning call outcome") }
}

fn main() {
    let (mut cases, mut partial, mut invalid) = (0, 0, 0);
    for n in [0usize, 1, 3, 8, 17, 65] {
        for cut in (0..=n+1).map(|i|i as u64).chain([u64::MAX]) {
            let width=n.saturating_sub(cut as usize);
            for halt in [0,1,(width/2) as u64,width as u64,width as u64+1,u64::MAX] {
                let (cap, mut words) = accepted(Words::create(n as u64));
                assert_eq!(cap, n as u64);
                let mut expected: Vec<_> = (0..n).map(|i| (i as u64)*17).collect();
                for &value in &expected { accepted(words.push(value)); }
                let mut refused=false;
                if cut>n as u64 {
                    refused=true; invalid+=1;
                } else {
                    for (i,word) in expected[cut as usize..].iter_mut().enumerate() {
                        let visit=i as u64+1;
                        *word+=visit;
                        if visit==halt { refused=true;partial+=1;break }
                    }
                }
                let arguments=match words.edit_child(cut,halt) {
                    Call::Success(args) => { assert!(!refused);args }
                    Call::Refused(args) => { assert!(refused);args }
                    _ => panic!("unexpected owning provider fault"),
                };
                assert_eq!(arguments,(cut,halt));
                // The same public handle remains usable after either exit.
                accepted(words.push(777));
                assert_eq!(accepted(words.pop()), (777,));
                for value in expected.into_iter().rev() { assert_eq!(accepted(words.pop()),(value,)); }
                assert!(matches!(words.pop(),Call::Refused(())));
                cases+=1;
            }
        }
    }
    println!("{cases} owning receiver calls; {partial} handler refusals with committed edits; {invalid} invalid cuts");
}
