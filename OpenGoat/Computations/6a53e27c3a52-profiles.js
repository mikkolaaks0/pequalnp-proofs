// Finite certificate search for 6a53e27c3a52. Run with Node, no dependencies.
// --json emits labels, surviving profiles, neighbor lists and simultaneous rounds.
// --bits uses direct big-integer shifts instead of a 2+3 split in the first sieve.
function solveDualProfiles(useBits = false) {
  function check(condition, message) {
    if (!condition) throw new Error(message)
  }
  function signedDivisors(bound) {
    const out = []
    for (let x = 1; x <= bound; x *= 2) out.push(x, -x)
    return out
  }
  function without(row, t) {
    const a = row.slice()
    const i = a.indexOf(t)
    check(i >= 0, 'missing edge')
    a.splice(i, 1)
    return a
  }
  const sum = (row, f) => row.reduce((total, a) => total + f(a), 0)
  const unique = a => [...new Set(a)]
  const asc = (a, b) => a - b
  function bits(sets) {
    let v = 1n
    for (const choices of sets) {
      let next = 0n
      for (const i of choices) next |= v << BigInt(i)
      v = next
      if (!v) break
    }
    return v
  }
  const has = (v, i) => i >= 0 && ((v >> BigInt(i)) & 1n) === 1n

  // B vertex = 0, A vertex = 1. The 36 edge IDs are grouped by their endpoints.
  // 0..11 cross the partition, 12..23 lie within A, 24..35 within B.
  const E = [], byR = [[], [], []]
  for (const r of [1, 2, 0]) {
    for (const x of signedDivisors(4)) for (const y of signedDivisors(32)) {
      const h = x + y, k = 4 / x - 32 / y
      if ((h + 3 * (2 * x - 2 - r)) % 9) continue
      const D = (3 * x + k - 3 + 3 * r) / 9
      check(Number.isInteger(D) && Math.abs(D) <= 5, 'D integrality')
      byR[r].push(E.length)
      E.push({ r, x, y, h, k, D })
    }
  }
  check(E.length === 36 && byR.every(v => v.length === 12), 'edge alphabet')
  const triples = new Map()
  for (const z of signedDivisors(8)) for (const w of signedDivisors(16)) {
    if ((z + w) % 3) continue
    const l = 8 / z - 16 / w, C = (3 * z + l - z - w) / 9
    check(Number.isInteger(C) && Math.abs(C) <= 3, 'C integrality')
    const sigma = (z + w) / 3
    if (!triples.has(sigma)) triples.set(sigma, [])
    triples.get(sigma).push({ z, w, C })
  }

  // With u as the vertex flag, an incident row has 3-u neighbors in A
  // followed by 3+u in B. Sort edge labels independently inside the two blocks.
  const raw = [[], []]
  for (const u of [0, 1]) {
    const p = []
    function visit(h) {
      const i = p.length
      if (i === 6) {
        if (h === 45 - 9 * u) raw[u].push(p.slice())
        return
      }
      const s = Number(i < 3 - u)
      for (const t of byR[u + s]) {
        if (i && i !== 3 - u && t < p[i - 1]) continue
        p.push(t)
        visit(h + E[t].h)
        p.pop()
      }
    }
    visit(0)
  }
  check(raw[0].length === 1992 && raw[1].length === 2065, 'raw row counts')

  // Write t=ij for the center, a=ik and b=jk for the other two edges.
  // The hypotheses imply sum(z+w)=3*h_t+3*r_t+9 and hence
  // sum C = D_t + D_profile(i) + D_profile(j).
  // Indeed, 9D_profile(i) = 3X_i + K_i - 9 + 15u because sum r = 5u + 3.
  // Expanding 9 sum C = 3 sum z + sum (8/z - 16/w) - sum(z+w)
  // gives 3x_t + k_t + 3(X_i + X_j) + K_i + K_j - 21 + 18r_t.
  // No consistency between different centers' choices of z,w is assumed.
  const sigmaOf = (t, a, b, s) =>
    (E[t].h + E[a].h + E[b].h - 18) / 3 + E[t].r + s

  // First sieve. Only the six edges at i are known. Any compatible assignment
  // to the five edges b has the specified total code. A collision is harmless.
  const menuCache = new Map()
  function atom(u, t, a) {
    const key = (36 * u + t) * 36 + a
    if (menuCache.has(key)) return menuCache.get(key)
    const v = E[t].r - u, s = E[a].r - u
    const codes = []
    for (const b of byR[v + s]) {
      const sigma = sigmaOf(t, a, b, s)
      for (const { z, C } of triples.get(sigma) || []) {
        const q = 15487 + 9 * E[b].h - 751 * (z - E[b].x) - 806 * (C - E[b].D)
        check(q >= 0 && q <= 30974, 'atom range')
        codes.push(q)
      }
    }
    const out = { key, choices: unique(codes) }
    menuCache.set(key, out)
    return out
  }
  const pairSums = new Map()
  function canReach(menus, target) {
    if (menus.some(a => !a.choices.length)) return false
    if (useBits) return has(bits(menus.map(a => a.choices)), target)
    const [a, b, c, d, e] = menus
    const key = Math.min(d.key, e.key) * 3000 + Math.max(d.key, e.key)
    if (!pairSums.has(key)) {
      const set = new Set()
      for (const x of d.choices) for (const y of e.choices) set.add(x + y)
      pairSums.set(key, set)
    }
    const pair = pairSums.get(key)
    for (const x of a.choices) for (const y of b.choices) for (const z of c.choices)
      if (pair.has(target - x - y - z)) return true
    return false
  }
  function profileOK(u, row) {
    const tests = unique(row).map(t => {
      const { x, h, r, D } = E[t], v = r - u, rest = without(row, t)
      const menus = rest.map(a => atom(u, t, a)).sort((a, b) => a.choices.length - b.choices.length)
      const target = 77435 + 9 * (45 - 9 * v - h)
        - 751 * (3 * x + h - 20 + r + sum(rest, a => E[a].x))
        - 806 * (3 * D + sum(rest, a => E[a].D))
      return { menus, target, cost: menus.reduce((s, a) => s * a.choices.length, 1) }
    })
    tests.sort((a, b) => a.cost - b.cost)
    return tests.every(t => canReach(t.menus, t.target))
  }
  const P = []
  for (const u of [0, 1]) for (const row of raw[u]) {
    if (!profileOK(u, row)) continue
    const X = sum(row, t => E[t].x), K = sum(row, t => E[t].k), D = sum(row, t => E[t].D)
    const n0 = row.filter(t => t === 0).length
    const W = 17 * X + 3 * K - 99 - 11 * u + (2 * u - 1) * n0
    P.push({ u, row, X, K, D, W, links: Object.fromEntries(unique(row).map(t => [t, []])) })
  }
  pairSums.clear()
  const counts = ids => [0, 1].map(u => ids.filter(i => P[i].u === u).length)
  const ids = P.map((_, i) => i)
  check(counts(ids).join(',') === '173,235', 'first sieve')

  // Pair sieve. For a common t remove one copy at each endpoint. The remaining
  // 3-r A slots and 2+r B slots can be matched by within-block permutations.
  function permutations(n) {
    if (n === 0) return [[]]
    return permutations(n - 1).flatMap(p =>
      Array.from({ length: n }, (_, j) => [...p.slice(0, j), n - 1, ...p.slice(j)]))
  }
  const matchings = [0, 1, 2].map(r => permutations(3 - r).flatMap(a =>
    permutations(2 + r).map(b => a.concat(b.map(j => j + 3 - r)))))
  const signatures = new Map(), matchingMasks = new Map()
  const valueSets = new Map([...triples].map(([sigma, list]) =>
    [sigma, unique(list.map(({ z, C }) => 131 + z + 41 * C))]))
  function residual(p, t) {
    const rest = without(p.row, t)
    const ha = rest.filter(j => E[j].r > p.u).map(j => E[j].h / 3).sort(asc)
    const hb = rest.filter(j => E[j].r === p.u).map(j => E[j].h / 3).sort(asc)
    const values = ha.concat(hb)
    return { values, key: values.reduce((n, v) => 32 * n + v + 12, 0) }
  }
  const residuals = P.map(p => Object.fromEntries(unique(p.row).map(t => [t, residual(p, t)])))
  function maskFor(t, a, b) {
    const key = [t, Math.min(a.key, b.key), Math.max(a.key, b.key)].join(',')
    if (matchingMasks.has(key)) return matchingMasks.get(key)
    const { r, h } = E[t]
    let mask = 0n
    match: for (const perm of matchings[r]) {
      const sigma = []
      for (let k = 0; k < 5; k++) {
        const s = Number(k < 3 - r)
        const v = h / 3 + a.values[k] + b.values[perm[k]] - 6 + r + s
        if (!valueSets.has(v)) continue match
        sigma.push(v)
      }
      sigma.sort(asc)
      const signature = sigma.join(',')
      if (!signatures.has(signature)) signatures.set(signature, bits(sigma.map(v => valueSets.get(v))))
      mask |= signatures.get(signature)
    }
    matchingMasks.set(key, mask)
    return mask
  }
  for (let i = 0; i < P.length; i++) {
    const p = P[i], centers = unique(p.row)
    // Equal profiles at distinct vertices are allowed, hence j=i is included.
    for (let j = i; j < P.length; j++) {
      const q = P[j]
      for (const t of centers) {
        const { r, x, h, D } = E[t]
        if (p.u + q.u !== r || !q.links[t]) continue
        const target = 655 + x + h + p.X + q.X - 20 + r + 41 * (D + p.D + q.D)
        if (!has(maskFor(t, residuals[i][t], residuals[j][t]), target)) continue
        p.links[t].push(j)
        if (i !== j) q.links[t].push(i)
      }
    }
  }

  // W sums to 17*84 + 3*(-234) - 7*99 - 3*11 = 0 because the signed
  // number of cross edges of type (1,2) cancels between A and B.
  // Each test uses all six slots, including repetitions, and the previous
  // live set. It is not necessary to match the six neighbors to one another.
  const shift = 466
  check(P.every(p => p.W >= -shift && p.W <= 291), 'W range')
  const rounds = [ids]
  for (let step = 0; step < 6; step++) {
    const live = new Set(rounds[step])
    rounds.push(rounds[step].filter(i => {
      const p = P[i]
      const choices = p.row.map(t => unique(p.links[t].filter(j => live.has(j)).map(j => shift + P[j].W)))
      return has(bits(choices), 6 * shift - p.W)
    }))
  }
  const sizes = rounds.map(counts)
  const expected = [[173,235],[85,63],[38,27],[22,21],[10,10],[4,5],[1,1]]
  check(JSON.stringify(sizes) === JSON.stringify(expected), 'W rounds')
  const survivors = rounds.at(-1).map(i => P[i].row)
  check(survivors.every(p => p.every(t => E[t].x === 2 ** E[t].r && E[t].x * E[t].y === 8)), 'noncanonical survivor')
  return {
    summary: { raw: raw.map(v => v.length), sizes, signatures: signatures.size,
      matchingMasks: matchingMasks.size, survivors },
    labels: E, profiles: P, rounds
  }
}

const dualProfileResult = solveDualProfiles(process.argv.includes('--bits'))
console.log(JSON.stringify(process.argv.includes('--json') ? dualProfileResult : dualProfileResult.summary))
