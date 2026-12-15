#!/usr/bin/env node
// Recompute a certificate with the same engine the lab uses:  node engine_cli.js -3 1/2,1/2,1/2,1/2 > certificate.json
const path = require('path');
const O = require(path.join(__dirname, '..', 'engine.js'));
const [e0s, rss] = process.argv.slice(2);
if (!/^-?\d+$/.test(e0s || '')) { console.error('usage: node engine_cli.js <e0> <r1,r2,...>'); process.exit(2); }
const raw = (rss || '').split(',').map(s => s.trim()).filter(Boolean);
const R = O.analyse(parseInt(e0s, 10), raw.map(O.parseFrac), { budget: 3e6, maxClasses: 6000, steinCap: 3000 });
if (R.inexact) { console.error('numbers leave the safe integer range'); process.exit(1); }
process.stdout.write(JSON.stringify(O.certificate(R, { e0: parseInt(e0s, 10), rs: raw }), null, 1) + '\n');
