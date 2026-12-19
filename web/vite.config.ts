import { defineConfig } from 'vite'

export default defineConfig({
  base: '/socratic-lean4/',
  build: {
    rolldownOptions: {
      // This is a client-only site. Radix marks client modules for server-component frameworks.
      checks: { moduleLevelDirective: false },
      output: {
        codeSplitting: {
          groups: [
            { name: 'framework', test: /node_modules/ },
            { name: 'exercises', test: /Exercises\// },
          ],
        },
      },
    },
  },
  server: {
    fs: {
      allow: ['..'],
    },
  },
})
