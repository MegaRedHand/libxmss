//! Every engine of this CPU against the scalar one, on a little of everything: for emulators, which are
//! too slow for the tests.

use libxmss::dispatch::{Counter, Engine};

fn main() {
    let (p, seed) = ([0xab; 20], std::array::from_fn(|i| i as u8 * 7));
    let x = std::array::from_fn(|i| (i % 4) as u8);
    let block = std::array::from_fn(|i| {
        if i < 2 {
            0
        } else {
            0x0123_4567_89ab_cdef * i as u64
        }
    });
    let run = |engine: Engine| {
        let mut tree = Box::new([[0; 3]; 2048]);
        engine.subtree(&p, &seed, 8, 1, &mut tree);
        let searched = engine.search(&block, Counter::new(&[0xff; 20]), 0, 16);
        (
            tree[0],
            tree[1],
            tree[1024],
            searched,
            engine.open(&p, &seed, 9, &x),
        )
    };
    let expected = run(Engine::SCALAR);
    for engine in Engine::available() {
        assert!(run(engine) == expected, "{engine:?}");
        println!("{engine:?} agrees");
    }
}
