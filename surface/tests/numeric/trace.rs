// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
struct Leaf(u64, bool);
struct Store {
    rows: Vec<Leaf>,
    mirrors: Vec<Leaf>,
    child: Leaf,
}

macro_rules! observer {
    ($entry:ident) => {
        mod $entry;

        impl $entry::Host for Store {
            type Store = Store;
            type Row = Leaf;
            type Twin = Leaf;

            fn store_rows(x: &Store) -> &[Leaf] {
                print!("Store.rows ");
                &x.rows
            }
            fn store_mirrors(x: &Store) -> &[Leaf] {
                print!("Store.mirrors ");
                &x.mirrors
            }
            fn store_child(x: &Store) -> &Leaf {
                print!("Store.child ");
                &x.child
            }
            fn row_value(x: &Leaf) -> u64 {
                print!("Row.value ");
                x.0
            }
            fn twin_value(x: &Leaf) -> u64 {
                print!("Twin.value ");
                x.0
            }
            fn row_ready(x: &Leaf) -> bool {
                print!("Row.ready ");
                x.1
            }
            fn twin_ready(x: &Leaf) -> bool {
                print!("Twin.ready ");
                x.1
            }
        }
    }
}

fn observe(result: Option<u64>) {
    match result {
        Some(value) => println!("{value}"),
        None => println!("err"),
    }
}
