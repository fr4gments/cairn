//! Declarations being followed, to stop when one leads back to itself.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hash::Hash;

use anyhow::Result;

/// Declarations followed at the same time.
const MAX_DEPTH: usize = 128;

#[derive(Default)]
pub struct Trail {
    active: RefCell<Vec<(i64, String)>>,
    /// The answer being built was cut short: it depends on the declaration at this place.
    cut: Cell<Option<usize>>,
}

impl Trail {
    /// True when following `name` again would not end.
    pub fn is_active(&self, file: i64, name: &str) -> bool {
        let active = self.active.borrow();
        let found = active.iter().position(|(f, n)| *f == file && n == name);
        let found = found.or((active.len() >= MAX_DEPTH).then_some(0));
        if let Some(at) = found {
            self.cut
                .set(Some(self.cut.get().map_or(at, |cut| cut.min(at))));
        }
        found.is_some()
    }

    /// True when the same name is being followed, in this file or in another one.
    pub fn is_followed(&self, name: &str) -> bool {
        self.active
            .borrow()
            .iter()
            .any(|(_, active)| active == name)
    }

    pub fn enter(&self, file: i64, name: &str) {
        self.active.borrow_mut().push((file, name.to_string()));
    }

    pub fn leave(&self) {
        self.active.borrow_mut().pop();
    }

    /// Keeps the answer of `find`, unless it depends on the way that led here.
    pub fn remember<K: Eq + Hash, V: Clone>(
        &self,
        answers: &RefCell<HashMap<K, V>>,
        key: K,
        find: impl FnOnce() -> Result<V>,
    ) -> Result<V> {
        let before = self.cut.take();
        let answer = find()?;
        let depth = self.active.borrow().len();
        let cut = self.cut.get().filter(|cut| *cut < depth);
        if cut.is_none() {
            answers.borrow_mut().insert(key, answer.clone());
        }
        self.cut.set(match (before, cut) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        });
        Ok(answer)
    }
}
