use std::hint::black_box;
extern "C" {
    fn text_meter(active: u64, sample: u64) -> bool;
    fn vive_ascii_region(raw: *const u8, n: usize, out: *mut u8, cap: usize,
                         lo: u64, hi: u64, op: u64, result: *mut u64) -> bool;
}

fn visit_words<'a>(mut words: impl DoubleEndedIterator<Item=&'a str>, direction: u64, mut take: impl FnMut(&str)) {
    let mut count=0;
    loop {
        let back=direction==1 || (direction==2 && count&1!=0);
        let Some(word)=(if back {words.next_back()} else {words.next()}) else {break};
        take(word);
        count+=1;
    }
}

fn visit(text: &str, op: u64, mut out: Option<&mut [u8]>) -> u64 {
    let (mut sample, mut pos) = (0u64, 0usize);
    let mut take = |item: &str| {
        let n = item.len();
        sample = sample.wrapping_mul(257).wrapping_add(n as u64).wrapping_add(1);
        if let Some(frame) = out.as_deref_mut() {
            frame[pos..pos+8].copy_from_slice(&(n as u64).to_le_bytes());
            frame[pos+8..pos+8+n].copy_from_slice(item.as_bytes());
            pos += 8+n;
        }
    };
    if op >= 12 {
        take(match op {12 => text.trim_start(), 13 => text.trim_end(), 14 => text.trim(), _ => unreachable!()});
    } else if op >= 9 {
        visit_words(text.split_whitespace(), op-9, &mut take);
    } else if op >= 6 {
        let mut lines = text.lines();
        let mut count = 0;
        loop {
            let back = op == 7 || (op == 8 && count & 1 != 0);
            let Some(item) = (if back { lines.next_back() } else { lines.next() }) else { break };
            take(item);
            count += 1;
        }
    } else if op < 3 {
        visit_words(text.split_ascii_whitespace(), op, &mut take);
    } else {
        take(match op {3 => text.trim_ascii_start(), 4 => text.trim_ascii_end(),
                       5 => text.trim_ascii(), _ => unreachable!()});
    }
    sample
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let n: usize = args[3].parse().unwrap();
    let op: u64 = args[4].parse().unwrap();
    let pattern = match args[2].as_str() {
        "spaces" => " \t\r\n\u{c}", "solid" => "a", "dense" => "x ",
        "unicode" => "é\u{a0} x\u{b}中\t", "vertical" => "\u{b}x\u{b}\t",
        "edges" => " ", "wide-space" => "中\u{1680}é\u{2003}ß\u{2028}🙂\u{3000}",
        "lf" => "x\n", "crlf" => "x\r\n", "blank" => "\n", "long-line" => "q",
        "unicode-lines" => "é🙂\r\n中\u{2028}\n", "stray-cr" => "a\rb\n\r\n",
        _ => unreachable!(),
    };
    let mut text = pattern.repeat(n/pattern.len());
    if args[2] == "edges" { text.replace_range(n/2..n/2+1,"x"); }
    let raw = format!("abcde{text}xyz").into_bytes();
    let lo = 5;
    let hi = raw.len()-3;
    let mut out = vec![165; 9*(hi-lo+1)+16];
    let root = String::from_utf8(raw.clone()).unwrap();
    let view = black_box(&root[lo..hi]);
    let measured = if args[1] == "rust" {
        unsafe { text_meter(1,0) };
        let score = black_box(visit(view,op,None));
        unsafe { text_meter(0,score) };
        visit(view,op,Some(&mut out));
        score
    } else {
        let mut score = 0;
        assert!(unsafe {vive_ascii_region(raw.as_ptr(),raw.len(),out.as_mut_ptr(),out.len(),
                                          lo as u64,hi as u64,op,&mut score)});
        score
    };
    let mut expected = vec![165; out.len()];
    assert_eq!(measured,visit(view,op,Some(&mut expected)));
    assert_eq!(out,expected);
    println!("{measured} {}",out.iter().fold(0u64,|h,b|h.wrapping_mul(257).wrapping_add(*b as u64)));
}
