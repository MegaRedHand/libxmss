#!/bin/sh
# Makes .x86_64/, the Lean project of the x86-64 model: the proofs of lean/, except the ones in
# x86_64/OMIT, with the model and the proofs of x86_64/ in place of the Arm ones. Run it in verification/.
set -eu
mkdir -p .x86_64/.lake
[ -e .x86_64/.lake/packages ] || ln -s ../../lean/.lake/packages .x86_64/.lake/packages
# --checksum: a file with the same contents keeps its time, and Lake does not build it again.
rsync -a --checksum --delete --exclude /.lake --exclude /Libxmss/Code --exclude-from x86_64/OMIT \
  lean/ .x86_64.new/
rsync -a x86_64/ .x86_64.new/
rsync -a --checksum --delete --exclude /.lake .x86_64.new/ .x86_64/
rm -rf .x86_64.new
