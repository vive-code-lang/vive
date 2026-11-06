// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use query::{
    mapper::{OrderBy, OrderCondition, OrderDirection, Select},
    planner::Planner,
};
use schema::{CollectionVersion, FieldDescription, FieldKind, IndexDescription};
use std::{hint::black_box, time::Instant};

fn fixture(width: usize, count: usize, winner: usize) -> (CollectionVersion, Select) {
    let names: Vec<_> = (0..width).map(|i| format!("field_{i}")).collect();
    let fields = names.iter().enumerate().map(|(i, name)| {
        FieldDescription::new(i.to_string(), name.clone(), FieldKind::int())
    }).collect();
    let mut schema = CollectionVersion::new("C", "version", "collection", fields);
    let mut order = OrderBy::new();
    for field in &names {
        order = order.with_condition(OrderCondition::new(field, OrderDirection::Asc));
    }
    for ordinal in 0..count {
        let mut index = IndexDescription::new(format!("ix{ordinal}"));
        for (i, name) in names.iter().enumerate() {
            index = index.with_field(name, ordinal != winner && i + 1 == width);
        }
        schema.indexes.push(index);
    }
    let select = Select::new("C").with_field_name(&names[0]).with_order(order);
    (schema, select)
}

pub fn run<T>(start: impl FnOnce() -> T, finish: impl FnOnce(T)) {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let width = args[0].parse().unwrap();
    let count = args[1].parse().unwrap();
    let winner = args[2].parse().unwrap();
    let fresh_calls = match args[3].as_str() {
        "warm" => 0,
        "cold" => 1,
        "pair" => 2,
        other => panic!("unknown planner lifetime {other}"),
    };
    let calls: usize = args[4].parse().unwrap();
    let (schema, select) = fixture(width, count, winner);
    let planner = Planner::new(vec![schema.clone()]);
    // First use and preparation on reuse both precede the steady-state clock.
    for _ in 0..2 {
        let result = planner.plan_with_index_info(&select).unwrap();
        assert_eq!(result.index_scan.map(|index| index.index_name),
                   (count != 0).then(|| format!("ix{winner}")));
    }

    let mark = start();
    for _ in 0..calls {
        if fresh_calls > 0 {
            let fresh = Planner::new(vec![black_box(&schema).clone()]);
            for _ in 0..fresh_calls {
                black_box(fresh.plan_with_index_info(black_box(&select)).unwrap());
            }
        } else {
            black_box(planner.plan_with_index_info(black_box(&select)).unwrap());
        }
    }
    finish(mark);
}

fn main() {
    run(Instant::now, |mark| println!("{}", mark.elapsed().as_nanos()));
}
