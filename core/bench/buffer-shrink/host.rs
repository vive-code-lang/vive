#![allow(dead_code, non_snake_case)]
mod api { include!(env!("VIVE_HOST_OWNED_API")); }
use api::*;
use shrink_provider as host;
use std::collections::BTreeSet;

fn accepted<O,E,I>(result: Call<O,E,I>) -> O {
    match result { Call::Success(v) => v, _ => panic!("unexpected refusal") }
}

fn main() {
    let mut cases = 0;
    let mut refusals = 0;
    for cap in [0u64, 1, 7, 32, 65] {
        for n in BTreeSet::from([0, cap.min(1), cap / 2, cap]) {
            for floor in BTreeSet::from([0, n, cap.saturating_sub(1), cap, cap+1, u64::MAX]) {
                let target = n.max(floor).min(cap);
                let tries = target != 0 && target != cap;
                for denied in [false, true].into_iter().take(if tries { 2 } else { 1 }) {
                    host::begin();
                    let (mut v, _) = accepted(Values::new(cap));
                    let mut original = Vec::new();
                    for i in 0..n {
                        let value = host::Value::new(i);
                        original.push(value.original());
                        accepted(v.push(value));
                    }
                    let slots: Vec<usize> = (0..n).map(|i| accepted(v.at(i)).1 as *const _ as usize).collect();
                    let before = host::attempts();
                    if denied { host::deny(); }
                    let result = v.trim(floor);
                    assert_eq!(matches!(result, Call::Refused(_)), denied);
                    assert_eq!(host::attempts()-before, usize::from(tries));
                    assert_eq!(accepted(v.room()).0, if denied { cap } else { target });
                    for i in 0..n {
                        let resident = accepted(v.at(i)).1;
                        assert_eq!(resident.original(), original[i as usize]);
                        let addr = resident as *const _ as usize;
                        assert_eq!(addr % 64, 0);
                        assert_eq!(addr == slots[i as usize], denied || target==cap);
                    }
                    for i in (n/2..n).rev() {
                        let value = accepted(v.pop()).0;
                        assert_eq!(value.original(), original[i as usize]);
                        drop(value);
                    }
                    drop(v);
                    host::finish(&original);
                    cases += 1;
                    refusals += usize::from(denied);
                }
            }
        }
    }
    println!("{cases} aligned host histories, {refusals} shrink refusals");
}
