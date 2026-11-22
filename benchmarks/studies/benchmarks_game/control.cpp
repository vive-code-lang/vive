// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Single-threaded controls for the numerical and allocation workloads.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <numeric>
#include <string>
#include <vector>

void dna(const std::string&, size_t);

void fannkuch(size_t n) {
    std::vector<size_t> a(n), order(n), rotations(n);
    std::iota(a.begin(), a.end(), 0);
    long peak = 0, checksum = 0, sign = 1;
    while (true) {
        if (a[0]) {
            std::copy(a.begin(), a.end(), order.begin());
            long flips = 0;
            while (size_t last = order[0]) {
                std::reverse(order.begin(), order.begin() + last + 1);
                ++flips;
            }
            peak = std::max(peak, flips);
            checksum += sign * flips;
        }
        sign = -sign;
        size_t j = 1;
        for (; j < n; ++j) {
            std::rotate(a.begin(), a.begin() + 1, a.begin() + j + 1);
            if (++rotations[j] <= j) break;
            rotations[j] = 0;
        }
        if (j == n) break;
    }
    printf("%ld\nPfannkuchen(%zu) = %ld\n", checksum, n, peak);
}

struct Node {
    std::unique_ptr<Node> left, right;
    size_t check() const { return left ? 1 + left->check() + right->check() : 1; }
};

std::unique_ptr<Node> grow(int d) {
    if (!d) return std::make_unique<Node>();
    return std::make_unique<Node>(Node{grow(d - 1), grow(d - 1)});
}

void trees(int depth) {
    int m = std::max(6, depth);
    printf("stretch tree of depth %d\t check: %zu\n", m + 1, grow(m + 1)->check());
    auto tree = grow(m);
    for (int d = 4; d <= m; d += 2) {
        size_t iterations = size_t{1} << (m + 4 - d), sum = 0;
        for (size_t i = 0; i < iterations; ++i) sum += grow(d)->check();
        printf("%zu\t trees of depth %d\t check: %zu\n", iterations, d, sum);
    }
    printf("long lived tree of depth %d\t check: %zu\n", m, tree->check());
}

using Vec = std::vector<double>;

double element(size_t i, size_t j) {
    size_t k = i + j;
    return 1.0 / double(k * (k + 1) / 2 + i + 1);
}

template<bool transpose>
void multiply(const Vec& x, Vec& y) {
    for (size_t i = 0; i < x.size(); ++i) {
        double sum = 0;
        for (size_t j = 0; j < x.size(); ++j)
            sum += (transpose ? element(j, i) : element(i, j)) * x[j];
        y[i] = sum;
    }
}

void normal(const Vec& src, Vec& work, Vec& dst) {
    multiply<false>(src, work);
    multiply<true>(work, dst);
}

void norm(size_t n) {
    Vec u(n, 1.0), v(n), work(n);
    for (int i = 0; i < 10; ++i) {
        normal(u, work, v);
        normal(v, work, u);
    }
    double uv = std::inner_product(u.begin(), u.end(), v.begin(), 0.);
    double vv = std::inner_product(v.begin(), v.end(), v.begin(), 0.);
    printf("%.9f\n", sqrt(uv/vv));
}

bool inside(double cr, double ci) {
    double x = 0, y = 0, xx = 0, yy = 0;
    for (int k = 0; k < 50; ++k) {
        y = (x + x) * y + ci;
        x = xx - yy + cr;
        xx = x*x;
        yy = y*y;
        if (xx + yy > 4) return false;
    }
    return true;
}

void mandelbrot(size_t n) {
    printf("P4\n%zu %zu\n", n, n);
    std::vector<uint8_t> row((n + 7) / 8);
    for (size_t y = 0; y < n; ++y) {
        double ci = 2.0*y/n - 1.0;
        std::fill(row.begin(), row.end(), 0);
        for (size_t x = 0; x < n; ++x)
            if (inside(2.0*x/n - 1.5, ci)) row[x/8] |= 128 >> (x%8);
        fwrite(row.data(), 1, row.size(), stdout);
    }
}

using Triple = std::array<double, 3>;
struct Body { Triple p, v; double mass; };
using Bodies = std::array<Body, 5>;

double square(const Triple& v) { return v[0]*v[0] + v[1]*v[1] + v[2]*v[2]; }
Triple delta(const Body& a, const Body& b) {
    return {a.p[0]-b.p[0], a.p[1]-b.p[1], a.p[2]-b.p[2]};
}

double energy(const Bodies& system) {
    double total = 0;
    for (size_t i = 0; i < system.size(); ++i) {
        const auto& a = system[i];
        total += .5 * a.mass * square(a.v);
        for (size_t j = i + 1; j < system.size(); ++j)
            total -= a.mass * system[j].mass / sqrt(square(delta(a, system[j])));
    }
    return total;
}

void bodies(size_t n) {
    Bodies system{{
        {{0,0,0}, {0,0,0}, 1},
        {{4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01},
         {1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05}, 9.54791938424326609e-04},
        {{8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01},
         {-2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05}, 2.85885980666130812e-04},
        {{1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01},
         {2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05}, 4.36624404335156298e-05},
        {{1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01},
         {2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05}, 5.15138902046611451e-05}
    }};
    const double pi = 3.141592653589793, solar = 4*pi*pi;
    Triple momentum{};
    for (auto& a : system) {
        a.mass *= solar;
        for (int j = 0; j < 3; ++j) {
            a.v[j] *= 365.24;
            momentum[j] += a.mass * a.v[j];
        }
    }
    for (int j = 0; j < 3; ++j) system[0].v[j] = -momentum[j]/solar;
    printf("%.9f\n", energy(system));
    for (size_t t = 0; t < n; ++t) {
        for (size_t i = 0; i < system.size(); ++i) {
            auto& a = system[i];
            for (size_t j = i + 1; j < system.size(); ++j) {
                auto& b = system[j];
                auto d = delta(a, b);
                double d2 = square(d), factor = .01 / (d2 * sqrt(d2));
                for (int k = 0; k < 3; ++k) {
                    a.v[k] -= d[k]*b.mass*factor;
                    b.v[k] += d[k]*a.mass*factor;
                }
            }
            for (int k = 0; k < 3; ++k) a.p[k] += .01*a.v[k];
        }
    }
    printf("%.9f\n", energy(system));
}

// Gibbons' spigot in base 2^32, using z(3), z(4) and a common denominator.
struct Limb { uint32_t a, b, t; };
using Big = std::vector<Limb>;

int digit(const Big& z, bool upper) {
    int lo = 0, hi = 10;
    while (hi - lo > 1) {
        int d = (lo + hi)/2;
        int64_t gap = 0;
        for (auto i = z.rbegin(); i != z.rend(); ++i) {
            gap = (gap << 32) + (upper ? i->b : i->a) - int64_t(d)*i->t;
            if (gap < 0 || gap >= d) break;
        }
        if (gap < 0) hi = d; else lo = d;
    }
    return lo;
}

void pidigits(size_t n) {
    Big z{{3,4,1}};
    int64_t k = 1;
    size_t count = 0;
    std::string row;
    while (count < n) {
        int d = digit(z, false);
        int64_t a = 0, b = 0, t = 0;
        if (d == digit(z, true)) {
            row += char('0' + d);
            if (++count % 10 == 0 || count == n) {
                printf("%-10s\t:%zu\n", row.c_str(), count);
                row.clear();
            }
            for (auto& x : z) {
                a += 10 * (int64_t(x.a) - int64_t(d)*x.t);
                b += 10 * (int64_t(x.b) - int64_t(d)*x.t);
                x.a = uint32_t(a);
                x.b = uint32_t(b);
                a >>= 32; b >>= 32;
            }
        } else {
            for (auto& x : z) {
                a += (k+2)*x.a + (k-1)*x.b;
                b += 2LL*x.a + (2*k-1)*x.b;
                t += (2*k+1)*x.t;
                x = {uint32_t(a), uint32_t(b), uint32_t(t)};
                a >>= 32; b >>= 32; t >>= 32;
            }
            ++k;
        }
        if (a || b || t) z.push_back({uint32_t(a), uint32_t(b), uint32_t(t)});
    }
}

int main(int argc, char** argv) {
    const std::string name = argv[1];
    size_t n = argc > 2 ? std::stoull(argv[2]) : 0;
    if (name == "binary-trees") trees(n);
    else if (name == "fannkuch-redux") fannkuch(n);
    else if (name == "n-body") bodies(n);
    else if (name == "mandelbrot") mandelbrot(n);
    else if (name == "pidigits") pidigits(n);
    else if (name == "spectral-norm") norm(n);
    else dna(name, n);
}
