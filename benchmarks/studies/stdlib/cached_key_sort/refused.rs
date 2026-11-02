mod api { include!(env!("VIVE_HOST_OWNED_API")); }
use api::{Call, Words};

fn accepted<O,E,I>(value: Call<O,E,I>) -> O {
    match value { Call::Success(result) => result, _ => panic!("unexpected owner refusal") }
}

fn main() {
    let (_, mut words) = accepted(Words::create(4));
    for word in [9, 2, 9, 1] { accepted(words.push(word)); }
    for cut in [5, u64::MAX] {
        assert!(matches!(words.cached_child(cut, 1, 0), Call::Refused((seen, 1, 0)) if seen == cut));
    }
    let resident: Vec<_> = (0..4).map(|_| accepted(words.pop()).0).collect();
    assert_eq!(resident, [1, 9, 2, 9]);
    println!("2 refused suffix cuts retained 4 owning residents");
}
