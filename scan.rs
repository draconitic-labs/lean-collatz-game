// One settled bit per odd input coprime to three, in increasing order.
// An extra cache carries settled results beyond the current frontier.
use std::io::{self, Write};
const SLOTS: usize = 1 << 23;
const WIN: u8 = 1;
const LOSS: u8 = 2;
const UNKNOWN: u8 = 0;
struct Game {
    settled: Vec<u64>,
    future: Vec<u64>,
    active: [u64; 8192],
    front: u64,
    highest: u64,
    deepest: usize,
    calls: u64,
    bound: u64,
}

impl Game {
    fn solve(&mut self, x: u64, level: usize) -> u8 {
        // Value 1 is a loss. Every recursive argument is coprime to three.
        // This branch only looks up starts whose searches have finished.
        if x < self.front {
            let i = (x / 3) as usize;
            return LOSS - ((self.settled[i / 64] >> (i % 64)) & 1) as u8;
        }
        if level >= 400 || x >= (1u64 << 62) || self.calls >= self.bound {
            return UNKNOWN;
        }
        let j = x.wrapping_mul(0x6eed0e9da4d94a4f) as usize >> (64 - 23);
        let y = self.future[j];
        if y >> 2 == x {
            return (y & 3) as u8;
        }
        let t = ((x >> 1) & 8191) as usize;
        let saved = self.active[t];
        if saved == x {
            return UNKNOWN;
        }
        self.active[t] = x;
        self.highest = self.highest.max(x);
        self.deepest = self.deepest.max(level);
        self.calls += 1;
        let a = 3 * x + 1;
        let b = 3 * x - 1;
        let p = a >> a.trailing_zeros();
        let q = b >> b.trailing_zeros();
        let first = self.solve(p.min(q), level + 1);
        let result = if first == LOSS {
            WIN
        } else {
            let second = self.solve(p.max(q), level + 1);
            if second == LOSS {
                WIN
            } else if first == WIN && second == WIN {
                LOSS
            } else {
                UNKNOWN
            }
        };
        self.active[t] = saved;
        if result != UNKNOWN {
            self.future[j] = (x << 2) + result as u64;
        }
        result
    }
}

fn main() {
    let limit: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    assert!(limit >= 16 && limit <= 10_000_000_000 && limit % 16 == 0);
    let mut g = Game {
        settled: vec![0; (limit / 192 + 2) as usize],
        future: vec![0; SLOTS],
        active: [0; 8192],
        front: 3,
        highest: 1,
        deepest: 0,
        calls: 0,
        bound: 0,
    };
    let mut bits = io::BufWriter::new(io::stdout().lock());
    let mut byte = 0u8;
    let mut wins = 0u64;
    for n in (3..limit).step_by(2) {
        g.front = n;
        g.bound = g.calls + 8_000_000;
        let v = g.solve(n, 0);
        assert_ne!(v, UNKNOWN, "unresolved at {}", n);
        if v == WIN {
            wins += 1;
            byte |= 1u8 << ((n / 2) % 8);
            if n % 3 != 0 {
                let i = (n / 3) as usize;
                g.settled[i / 64] |= 1u64 << (i % 64);
            }
        }
        if n % 16 == 15 {
            bits.write_all(&[byte]).unwrap();
            byte = 0;
        }
        if n + 2 >= limit || n % 1_000_000_000 == 999_999_999 {
            eprintln!(
                "through {} wins {} max_stack_depth {} max_expanded {}",
                n, wins, g.deepest, g.highest
            );
        }
    }
    bits.flush().unwrap();
}
