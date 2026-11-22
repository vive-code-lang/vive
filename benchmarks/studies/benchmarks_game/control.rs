// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::io::{self, Write};
mod dna;

fn fannkuch(n: usize) {
    let mut a: Vec<_> = (0..n).collect();
    let mut order = vec![0; n];
    let mut rotations = vec![0; n];
    let (mut best, mut checksum, mut sign) = (0i64, 0i64, 1i64);
    loop {
        if a[0] != 0 {
            order.copy_from_slice(&a);
            let mut flips = 0;
            while order[0] != 0 {
                let last = order[0];
                order[..=last].reverse();
                flips += 1;
            }
            best = best.max(flips);
            checksum += sign * flips;
        }
        sign = -sign;
        let mut j = 1;
        while j < n {
            a[..=j].rotate_left(1);
            rotations[j] += 1;
            if rotations[j] <= j { break }
            rotations[j] = 0;
            j += 1;
        }
        if j == n { break }
    }
    println!("{checksum}\nPfannkuchen({n}) = {best}");
}

enum Node { Leaf, Branch(Box<Node>, Box<Node>) }

fn grow(n: usize) -> Box<Node> {
    Box::new(if n == 0 { Node::Leaf } else { Node::Branch(grow(n-1), grow(n-1)) })
}

fn check(root: &Node) -> usize {
    match root {
        Node::Branch(a, b) => 1 + check(a) + check(b),
        Node::Leaf => 1,
    }
}

fn trees(n: usize) {
    let m = n.max(6);
    println!("stretch tree of depth {}\t check: {}", m+1, check(&grow(m+1)));
    let tree = grow(m);
    for d in (4..=m).step_by(2) {
        let iterations = 1usize << (m+4-d);
        let count: usize = (0..iterations).map(|_| check(&grow(d))).sum();
        println!("{iterations}\t trees of depth {d}\t check: {count}");
    }
    println!("long lived tree of depth {m}\t check: {}", check(&tree));
}

fn element(i: usize, j: usize) -> f64 {
    let k = i + j;
    1.0 / (k*(k+1)/2 + i + 1) as f64
}

fn multiply<const TRANSPOSE: bool>(x: &[f64], y: &mut [f64]) {
    for (i, output) in y.iter_mut().enumerate() {
        let mut total = 0.;
        for (j, v) in x.iter().enumerate() {
            let a = if TRANSPOSE { element(j,i) } else { element(i,j) };
            total += a*v;
        }
        *output = total;
    }
}

fn normal(src: &[f64], work: &mut [f64], dst: &mut [f64]) {
    multiply::<false>(src, work);
    multiply::<true>(work, dst);
}

fn norm(n: usize) {
    let (mut u, mut v, mut work) = (vec![1.; n], vec![0.; n], vec![0.; n]);
    for _ in 0..10 {
        normal(&u, &mut work, &mut v);
        normal(&v, &mut work, &mut u);
    }
    let dot = |a: &[f64]| a.iter().zip(&v).map(|(x,y)| x*y).sum::<f64>();
    println!("{:.9}", (dot(&u)/dot(&v)).sqrt());
}

fn inside(cr: f64, ci: f64) -> bool {
    let (mut x, mut y, mut xx, mut yy) = (0.,0.,0.,0.);
    for _ in 0..50 {
        y = (x + x) * y + ci;
        x = xx - yy + cr;
        xx = x*x;
        yy = y*y;
        if xx + yy > 4. { return false }
    }
    true
}

fn mandelbrot(n: usize) {
    let mut output = io::BufWriter::new(io::stdout().lock());
    writeln!(output, "P4\n{n} {n}").unwrap();
    let mut row = vec![0u8; (n + 7)/8];
    for y in 0..n {
        let ci = 2. * y as f64 / n as f64 - 1.;
        row.fill(0);
        for x in 0..n {
            if inside(2. * x as f64 / n as f64 - 1.5, ci) {
                row[x / 8] |= 128 >> (x % 8);
            }
        }
        output.write_all(&row).unwrap();
    }
}

type Triple = [f64; 3];
struct Body { p: Triple, v: Triple, mass: f64 }

fn square(v: Triple) -> f64 { v[0]*v[0] + v[1]*v[1] + v[2]*v[2] }
fn delta(a: &Body, b: &Body) -> Triple {
    std::array::from_fn(|k| a.p[k] - b.p[k])
}

fn energy(system: &[Body; 5]) -> f64 {
    let mut total = 0.;
    for (i, a) in system.iter().enumerate() {
        total += 0.5 * a.mass * square(a.v);
        for b in &system[i+1..] {
            total -= a.mass * b.mass / square(delta(a,b)).sqrt();
        }
    }
    total
}

fn bodies(n: usize) {
    let mut system = [
        Body { p: [0.; 3], v: [0.; 3], mass: 1. },
        Body { p: [4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01],
               v: [1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05], mass: 9.54791938424326609e-04 },
        Body { p: [8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01],
               v: [-2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05], mass: 2.85885980666130812e-04 },
        Body { p: [1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01],
               v: [2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05], mass: 4.36624404335156298e-05 },
        Body { p: [1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01],
               v: [2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05], mass: 5.15138902046611451e-05 }
    ];
    let solar = 4. * std::f64::consts::PI * std::f64::consts::PI;
    let mut momentum = [0.; 3];
    for a in &mut system {
        a.mass *= solar;
        for k in 0..3 {
            a.v[k] *= 365.24;
            momentum[k] += a.mass * a.v[k];
        }
    }
    system[0].v = momentum.map(|x| -x/solar);
    println!("{:.9}", energy(&system));
    for _ in 0..n {
        for i in 0..system.len() {
            let (a, rest) = system[i..].split_first_mut().unwrap();
            for b in rest {
                let d = delta(a, b);
                let d2 = square(d);
                let factor = 0.01 / (d2*d2.sqrt());
                for k in 0..3 {
                    a.v[k] -= d[k]*b.mass*factor;
                    b.v[k] += d[k]*a.mass*factor;
                }
            }
            for k in 0..3 { a.p[k] += 0.01*a.v[k]; }
        }
    }
    println!("{:.9}", energy(&system));
}

type Limb = [u32; 3];

fn digit(z: &[Limb], endpoint: usize) -> i64 {
    let (mut lo, mut hi) = (0, 10);
    while hi - lo > 1 {
        let d = (lo + hi)/2;
        let mut gap = 0i64;
        for x in z.iter().rev() {
            gap = (gap << 32) + x[endpoint] as i64 - d*x[2] as i64;
            if gap < 0 || gap >= d { break }
        }
        if gap < 0 { hi = d } else { lo = d }
    }
    lo
}

fn pidigits(n: usize) {
    let mut z = vec![[3u32,4,1]];
    let mut k = 1;
    let mut count = 0;
    let mut row = String::new();
    while count < n {
        let d = digit(&z, 0);
        let (mut a, mut b, mut t) = (0,0,0);
        if d == digit(&z, 1) {
            row.push((b'0' + d as u8) as char);
            count += 1;
            if count % 10 == 0 || count == n {
                println!("{row:<10}\t:{count}");
                row.clear();
            }
            for x in &mut z {
                a += 10 * (x[0] as i64 - d*x[2] as i64);
                b += 10 * (x[1] as i64 - d*x[2] as i64);
                x[0] = a as u32;
                x[1] = b as u32;
                a >>= 32; b >>= 32;
            }
        } else {
            for x in &mut z {
                let [lo, hi, den] = x.map(i64::from);
                a += (k+2)*lo + (k-1)*hi;
                b += 2*lo + (2*k-1)*hi;
                t += (2*k+1)*den;
                *x = [a as u32, b as u32, t as u32];
                a >>= 32; b >>= 32; t >>= 32;
            }
            k += 1;
        }
        if a | b | t != 0 { z.push([a as u32, b as u32, t as u32]); }
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let name = args.next().unwrap();
    let n = args.next().map(|a| a.parse().unwrap()).unwrap_or_default();
    match name.as_str() {
        "binary-trees" => trees(n),
        "fannkuch-redux" => fannkuch(n),
        "mandelbrot" => mandelbrot(n),
        "n-body" => bodies(n),
        "pidigits" => pidigits(n),
        "spectral-norm" => norm(n),
        other => dna::run(other, n),
    }
}
