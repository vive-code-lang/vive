// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::collections::HashMap;
use std::io::{self, Read, Write};

fn rows(bases: impl Iterator<Item=u8>, out: &mut impl Write) {
    let mut buf = [0u8; 61*1024];
    let (mut used, mut column) = (0,0);
    for base in bases {
        buf[used] = base;
        used += 1;
        column += 1;
        if column == 60 {
            buf[used] = b'\n';
            used += 1;
            column = 0;
            if used == buf.len() {
                out.write_all(&buf).unwrap();
                used = 0;
            }
        }
    }
    if column != 0 { buf[used] = b'\n'; used += 1; }
    out.write_all(&buf[..used]).unwrap();
}

fn fasta(n: usize) {
    let alu = b"GGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGGGAGGCCGAGGCGGGCGGATCACCTGAGGTCAGGAGTTCGAGACCAGCCTGGCCAACATGGTGAAACCCCGTCTCTACTAAAAATACAAAAATTAGCCGGGCGTGGTGGCGCGCGCCTGTAATCCCAGCTACTCGGGAGGCTGAGGCAGGAGAATCGCTTGAACCCGGGAGGCGGAGGTTGCAGTGAGCCGAGATCGCGCCACTGCACTCCAGCCTGGGCGACAGAGCGAGACTCCGTCTCAAAAA";
    let mut out = io::stdout().lock();
    writeln!(out, ">ONE Homo sapiens alu").unwrap();
    rows(alu.iter().copied().cycle().take(2*n), &mut out);
    let mut seed = 42u32;
    let mut random = |header: &str, alphabet: &[u8], mut p: Vec<f64>, count| {
        writeln!(out, "{header}").unwrap();
        for i in 1..p.len() { p[i] += p[i-1]; }
        let stream = (0..count).map(|_| {
            seed = (seed * 3877 + 29573) % 139968;
            let sample = seed as f64 / 139968.0;
            alphabet[p.iter().position(|&limit| sample < limit).unwrap()]
        });
        rows(stream, &mut out);
    };
    let mut p = vec![0.02; 15];
    p[..4].copy_from_slice(&[0.27,0.12,0.12,0.27]);
    random(">TWO IUB ambiguity codes", b"acgtBDHKMNRSVWY", p, 3*n);
    random(">THREE Homo sapiens frequency", b"acgt",
           vec![0.3029549426680,0.1979883004921,0.1975473066391,0.3015094502008], 5*n);
}

fn records(mut data: &[u8], mut visit: impl FnMut(&[u8], &[u8])) {
    while !data.is_empty() {
        let n = data.iter().position(|&b| b==b'\n').map_or(data.len(), |i| i+1);
        let (header, rest) = data.split_at(n);
        let end = rest.iter().position(|&b| b==b'>').unwrap_or(rest.len());
        visit(header, &rest[..end]);
        data = &rest[end..];
    }
}

fn bases(s: &[u8]) -> impl DoubleEndedIterator<Item=u8> + '_ {
    s.iter().copied().filter(|&b| b!=b'\n' && b!=b'\r')
}

fn reverse(data: &[u8]) {
    let mut out = io::stdout().lock();
    records(data, |header, body| {
        out.write_all(header).unwrap();
        let map = b"?TVGHEFCDIJMLKNOPQYSAABWXRZ";
        rows(bases(body).rev().map(|x| map[(x & 31) as usize]), &mut out);
    });
}

type Counts = HashMap<u64, u64>;

fn digit(c: u8) -> u8 {
    match c & 31 { 1 => 0, 3 => 1, 7 => 2, 20 => 3, _ => unreachable!() }
}

fn tally(m: &mut Counts, s: &[u8], k: usize, f: usize) {
    for seq in s[f..].chunks_exact(k) {
        let key = seq.iter().fold(0, |a, &x| 4*a + x as u64);
        *m.entry(key).or_default() += 1;
    }
}

fn histogram(s: &[u8], k: usize) -> Counts {
    let mut m = Counts::new();
    for f in 0..k.min(s.len()) { tally(&mut m,s,k,f); }
    m
}

fn nucleotide(data: &[u8]) {
    let mut s = Vec::new();
    records(data, |header, body| {
        if header.split(|c| c.is_ascii_whitespace()).next() == Some(b">THREE".as_slice()) {
            s.reserve(body.len());
            s.extend(bases(body).map(digit));
        }
    });
    for k in [1,2] {
        let mut v: Vec<_> = histogram(&s,k).into_iter().collect();
        v.sort_by_key(|&(key,c)| (std::cmp::Reverse(c),key));
        for (key,c) in v {
            let code = key as usize;
            if k == 2 { print!("{}",b"ACGT"[code>>2] as char); }
            println!("{} {:.3}", b"ACGT"[code&3] as char, c as f64*100. / (s.len()-k+1) as f64);
        }
        println!();
    }
    for q in ["GGT","GGTA","GGTATT","GGTATTTTAATT","GGTATTTTAATTTATAGT"] {
        let m = histogram(&s,q.len());
        let key = q.bytes().fold(0, |a,c| 4*a + digit(c) as u64);
        println!("{}\t{q}",m.get(&key).unwrap_or(&0));
    }
}

struct Regex {
    mask: [u64;256],
    starts: u64,
    ends: u64,
    stars: u64,
}

impl Regex {
    fn compile(pattern: &str) -> Self {
        let mut result = Self { mask: [0;256], starts: 1, ends: 0, stars: 0 };
        let mut chars = pattern.bytes().peekable();
        let mut bit = 1;
        while let Some(c) = chars.next() {
            match c {
                b'|' => {
                    result.ends |= bit;
                    bit <<= 1;
                    result.starts |= bit;
                    continue;
                }
                b'.' => for (b,m) in result.mask.iter_mut().enumerate() {
                    if b != 10 { *m |= bit; }
                },
                b'[' => {
                    let negate = chars.next_if_eq(&b'^').is_some();
                    let members: Vec<_> = chars.by_ref().take_while(|&x| x != b']').collect();
                    for (b,m) in result.mask.iter_mut().enumerate() {
                        if members.contains(&(b as u8)) != negate { *m |= bit; }
                    }
                }
                b'\\' => result.mask[chars.next().unwrap() as usize] |= bit,
                _ => result.mask[c as usize] |= bit,
            }
            if chars.next_if_eq(&b'*').is_some() { result.stars |= bit; }
            bit <<= 1;
        }
        result.ends |= bit;
        result
    }

    fn count(&self, text: &[u8]) -> usize {
        let (mut active,mut count) = (0,0);
        for &c in text {
            active = ((active | self.starts) & self.mask[c as usize]) << 1;
            if active & self.ends != 0 { count += 1; active = 0; }
        }
        count
    }

    fn replace(&self, text: &[u8], value: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(text.len());
        let (mut first, mut i) = (0,0);
        while i < text.len() {
            let mut active = self.starts;
            let mut end = i;
            for (j,&c) in text[i..].iter().enumerate() {
                let hit = active & self.mask[c as usize];
                active = (hit << 1) | (hit & self.stars);
                active |= (active & self.stars) << 1;
                if active == 0 { break }
                if active & self.ends != 0 { end = i+j+1; }
            }
            if end == i { i += 1; continue }
            out.extend_from_slice(&text[first..i]);
            out.extend_from_slice(value);
            first = end;
            i = end;
        }
        out.extend_from_slice(&text[first..]);
        out
    }
}

fn redux(input: &[u8]) {
    let mut data = Regex::compile(">.*\n|\n").replace(input,b"");
    let clean = data.len();
    for pattern in ["agggtaaa|tttaccct","[cgt]gggtaaa|tttaccc[acg]",
        "a[act]ggtaaa|tttacc[agt]t","ag[act]gtaaa|tttac[agt]ct","agg[act]taaa|ttta[agt]cct",
        "aggg[acg]aaa|ttt[cgt]ccct","agggt[cgt]aa|tt[acg]accct","agggta[cgt]a|t[acg]taccct",
        "agggtaa[cgt]|[acg]ttaccct"] {
        println!("{pattern} {}", Regex::compile(pattern).count(&data));
    }
    for (pattern,value) in [("tHa[Nt]","<4>"),("aND|caN|Ha[DS]|WaS","<3>"),
        ("a[NSt]|BY","<2>"),("<[^>]*>","|"),(r"\|[^|][^|]*\|","-")] {
        data = Regex::compile(pattern).replace(&data, value.as_bytes());
    }
    println!("\n{}\n{clean}\n{}", input.len(), data.len());
}

pub fn run(name: &str, n: usize) {
    if name == "fasta" { return fasta(n) }
    let mut data = Vec::new();
    io::stdin().read_to_end(&mut data).unwrap();
    match name {
        "k-nucleotide" => nucleotide(&data),
        "reverse-complement" => reverse(&data),
        "regex-redux" => redux(&data),
        _ => unreachable!()
    }
}
