use std::io::{self, BufRead};
fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (a,b) = line.split_once('\t').unwrap();
        let a: i64 = a.parse().unwrap();
        let b: i64 = b.parse().unwrap();
        println!("{a}\t{b}\t{}", a.abs_diff(b));
    }
}
