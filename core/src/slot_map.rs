// SPDX-License-Identifier: Apache-2.0
use crate::Value;
use std::{
    collections::HashMap,
    hash::{BuildHasherDefault, Hasher},
};

pub(crate) type Slots = HashMap<usize, Value, BuildHasherDefault<SlotHasher>>;

#[derive(Default)]
pub(crate) struct SlotHasher(u64);

impl SlotHasher {
    const MULTIPLIER: u64 = 0xf135_7aea_2e62_a9c5;

    fn add(&mut self, word: u64) {
        self.0 = self.0.wrapping_add(word).wrapping_mul(Self::MULTIPLIER);
    }
}

impl Hasher for SlotHasher {
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.add(u64::from(byte));
        }
    }

    fn write_usize(&mut self, slot: usize) {
        self.add(slot as u64);
    }
}
